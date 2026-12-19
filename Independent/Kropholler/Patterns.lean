import Kropholler.Recut

namespace Kropholler
open Grp
variable {G : Type u} [Grp G] {H : Sub G} {A : G → Prop} {S : List G}
local postfix:max "⁻" => Grp.inverse

/-- Row of A at x, extended by false outside H. -/
def row (H : Sub G) (A : G → Prop) (x h : G) := h ∈ H ∧ A (h*x)
def fibre (H : Sub G) (A : G → Prop) (f x : G) := row H A x = row H A f
def sat (H : Sub G) (A : G → Prop) (f x : G) :=
  ∃ k, k ∈ H ∧ fibre H A f (k*x)

theorem row_move {x y k : G} (e : row H A x = row H A y) (hk : k ∈ H) :
    row H A (k*x) = row H A (k*y) := by
  funext h
  have he := iff_of_eq (congrFun e (h*k))
  unfold row at *
  rw [assoc,assoc] at he
  apply propext
  exact and_congr_right (fun hh => and_iff_right (H.prod hh hk) |>.symm |>.trans
    (he.trans (and_iff_right (H.prod hh hk))))

theorem row_step (al : almost H A) (s : G) :
    ∃ fs : List G, ∀ x, row H A x ≠ row H A (x*s) →
      ∃ f ∈ fs, rc H f (x*s) := by
  obtain ⟨l,hl⟩ := al s
  refine ⟨l.map (fun f => f*s),?_⟩
  intro x ne
  have ex : ∃ h, h ∈ H ∧ delta s A (h*x) := by
    apply Classical.byContradiction
    intro bad
    apply ne
    funext h
    apply propext
    apply and_congr_right
    intro hh
    rw [← assoc]
    exact Classical.byContradiction fun hn => bad ⟨h,hh,hn⟩
  obtain ⟨h,hh,e⟩ := ex
  obtain ⟨f,hf,hit⟩ := hl _ e
  refine ⟨_,List.mem_map.mpr ⟨_,hf,rfl⟩,?_⟩
  have u := H.prod (H.rev hh) hit
  simpa [rc,assoc] using u

theorem sat_of_rc {x f : G} (h : rc H f x) : sat H A f x :=
  ⟨(x*f⁻)⁻,H.rev h,by simp [fibre,assoc]⟩

theorem patterns (gen : Generates S) (H : Sub G) (A : G → Prop) (al : almost H A) :
    ∃ l : List G, ∀ x, ∃ f ∈ l, sat H A f x := by
  let l := S.flatMap fun s => (row_step al s).choose
  refine ⟨1 :: l,?_⟩
  intro x
  induction gen x with
  | empty => exact ⟨1,by simp,1,H.id,by simp [fibre]⟩
  | @snoc x s _ hs ih =>
    by_cases e : row H A x = row H A (x*s)
    · obtain ⟨f,hf,k,hk,h⟩ := ih
      exact ⟨f,hf,k,hk,(row_move e hk).symm.trans h⟩
    obtain ⟨f,hf,h⟩ := (row_step al s).choose_spec _ e
    exact ⟨f,List.mem_cons.mpr (.inr (List.mem_flatMap.mpr ⟨_,hs,hf⟩)),sat_of_rc h⟩

def rowStab (H : Sub G) (A : G → Prop) (f : G) : Sub G where
  holds k := k ∈ H ∧ fibre H A f (k*f)
  id := ⟨H.id,by simp [fibre]⟩
  prod {a b} ha hb := ⟨H.prod ha.1 hb.1, by
    unfold fibre
    rw [assoc]
    exact (row_move hb.2 ha.1).trans ha.2⟩
  rev {a} ha := ⟨H.rev ha.1,by
    have e := row_move ha.2 (H.rev ha.1)
    rw [undo] at e
    exact e.symm⟩

theorem fibre_left (H : Sub G) (A : G → Prop) (f : G) :
    leftInv (rowStab H A f) (fibre H A f) := by
  intro k hk x
  constructor
  · intro h
    have e := row_move h ((rowStab H A f).rev hk).1
    rw [undo] at e
    exact e.trans ((rowStab H A f).rev hk).2
  · intro h
    exact (row_move h hk.1).trans hk.2

theorem fibre_right (ri : rightInv H A) (f : G) : rightInv H (fibre H A f) := by
  intro x k hk
  have eq : row H A (x*k) = row H A x := by funext h; simp [row,← assoc,ri _ _ hk]
  unfold fibre; rw [eq]

theorem fibre_piece (H : Sub G) (A : G → Prop) (f g : G) :
    RelFin (rowStab H A f) (inter (rc H g) (fibre H A f)) := by
  classical
  by_cases ex : ∃ x, rc H g x ∧ fibre H A f x
  · obtain ⟨x,hx,fx⟩ := ex
    refine ⟨[x],?_⟩
    rintro y ⟨hy,fy⟩
    have k := rc_same hx hy
    have e := row_move fx k
    rw [redoR] at e
    exact ⟨x,by simp,k,e.symm.trans fy⟩
  · exact ⟨[],fun x hx => (ex ⟨x,hx⟩).elim⟩

theorem fibre_error (al : almost H A) (f s : G) :
    RelFin (rowStab H A f) (fun x => fibre H A f (x*s) ∧ ¬ fibre H A f x) := by
  obtain ⟨l,h⟩ := row_step al s
  have fin : RelFin (rowStab H A f) (fun y => (∃ g ∈ l, rc H g y) ∧ fibre H A f y) := by
    apply RelFin.pieces l (fun g => inter (rc H g) (fibre H A f)) (fun g _ => fibre_piece H A f g)
    rintro y ⟨⟨g,hg,k⟩,fy⟩
    exact ⟨g,hg,k,fy⟩
  apply (fin.right s⁻).sub
  rintro x ⟨hx,hn⟩
  rw [inv_inv]
  exact ⟨h x (fun e => hn (e.trans hx)),hx⟩

theorem fibre_almost (al : almost H A) (f : G) :
    almost (rowStab H A f) (fibre H A f) := by
  intro s
  apply ((fibre_error al f s).join ((fibre_error al f s⁻).right s⁻)).sub
  intro x
  simp only [delta,union,inv_inv,undoR]
  grind

theorem sat_large {f : G} (large : ¬ RelFin H (inter A (sat H A f))) :
    ¬ RelFin H (fibre H A f) := by
  rintro ⟨l,h⟩
  apply large
  refine ⟨l,?_⟩
  rintro x ⟨_,k,hk,fx⟩
  obtain ⟨g,hg,h⟩ := h _ fx
  exact ⟨_,hg,by simpa [rc,assoc] using H.prod (H.rev hk) h⟩

theorem fibre_proper (pr : proper H A) {f : G}
    (large : ¬ RelFin H (inter A (sat H A f))) :
    proper (rowStab H A f) (fibre H A f) := by
  classical
  have big := sat_large large
  have sub : Below (rowStab H A f) H := fun _ h => h.1
  refine ⟨fun h => big (h.change sub),?_⟩
  intro fin
  have other := fin.change sub
  by_cases all : ∀ k, k ∈ H → fibre H A f (k*f)
  · have ex : ∃ x, inter A (sat H A f) x :=
      Classical.byContradiction fun h => large ⟨[],fun x hx => (h ⟨x,hx⟩).elim⟩
    obtain ⟨x,hx,k,hk,h⟩ := ex
    have fx := (fibre_left H A f k ⟨hk,all k hk⟩ x).mp h
    apply pr.2
    apply other.sub
    intro y ny fy
    have eq : row H A x = row H A y := Eq.trans fx (Eq.symm fy)
    have yy := (iff_of_eq (congrFun eq 1)).mp ⟨H.id,by simpa using hx⟩
    exact ny (by simpa using yy.2)
  · simp only [Classical.not_forall,not_imp] at all
    obtain ⟨k,hk,miss⟩ := all
    obtain ⟨l,hl⟩ := other
    apply big
    refine ⟨l,?_⟩
    intro x fx
    have bad : ¬ fibre H A f (k*x) := fun h => miss ((row_move fx hk).symm.trans h)
    obtain ⟨g,hg,hit⟩ := hl _ bad
    exact ⟨_,hg,by simpa [rc,assoc] using H.prod (H.rev hk) hit⟩

/-- Dunwoody–Roller reduction with the original right invariance retained. -/
theorem dunwoodyRoller (S : List G) (gen : Generates S) (H : Sub G) (A : G → Prop)
    (ri : rightInv H A) (al : almost H A) (pr : proper H A) :
    ∃ (L : Sub G) (C : G → Prop), Below L H ∧ leftInv L C ∧ rightInv H C ∧
      almost L C ∧ proper L C := by
  classical
  obtain ⟨l,hl⟩ := patterns gen H A al
  have large : ∃ f ∈ l, ¬ RelFin H (inter A (sat H A f)) := by
    apply Classical.byContradiction
    intro no
    apply pr.1
    apply RelFin.pieces l (fun f => inter A (sat H A f))
    · exact fun f hf => Classical.byContradiction fun bad => no ⟨f,hf,bad⟩
    · intro x hx
      obtain ⟨f,hf,k⟩ := hl x
      exact ⟨_,hf,hx,k⟩
  obtain ⟨f,_,big⟩ := large
  exact ⟨rowStab H A f,fibre H A f,fun _ h => h.1,fibre_left H A f,
    fibre_right ri f,fibre_almost al f,fibre_proper pr big⟩

theorem ordinaryReplacement (S : List G) (gen : Generates S) (H : Sub G) (A : G → Prop)
    (ri : rightInv H A) (al : almost H A) (pr : proper H A) :
    ∃ (P : Sub G) (D : G → Prop), Below P H ∧ leftInv P D ∧ proper P D ∧
      almost P D ∧ RightFinite H D ∧
      Orientation.FiniteSet (fun E => (∃ g, E = tr g D) ∧ Cross D E) := by
  obtain ⟨L,C,sub,le,rh,ac,pc⟩ := dunwoodyRoller S gen H A ri al pr
  have rl : rightInv L C := fun x k hk => rh x k (sub k hk)
  obtain ⟨P,B,adm,_,sm,_⟩ := reduction S gen L C le rl ac pc
  obtain ⟨cs,fin⟩ := survivors gen adm rl sm
  have rb := adm.alg.right rh
  obtain ⟨X,h,orb⟩ := Seed.eliminate cs adm.left adm.ai rb (adm.right rl)
  have err := recut_error h.1 gen.connected adm.ai adm.prop
  exact ⟨P,recut X B,fun p hp => sub _ (adm.le p hp),recut_left X adm.left,
    near_proper err adm.prop,near_almost err adm.ai,finite_right rb orb,
    finite_cross h adm.left adm.ai fin⟩
end Kropholler
