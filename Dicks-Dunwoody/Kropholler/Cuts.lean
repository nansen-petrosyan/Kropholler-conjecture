import Kropholler.Count
namespace Kropholler.Cuts
open Orientation
variable {V : Type u}
abbrev Cut (V : Type u) := V → Prop
abbrev Edge (V : Type u) := V × V
abbrev Graph (V : Type u) := V → V → Prop
def bd (R : Graph V) (A : Cut V) (e : Edge V) :=
  R e.1 e.2 ∧ A e.1 ≠ A e.2
def Conn (R : Graph V) := ∀ A : Cut V, (∃ x, A x) → (∃ y, ¬ A y) → ∃ e, bd R A e
def Minimal (R : Graph V) (A : Cut V) :=
  ∀ B, (∃ e, bd R B e) → (∀ e, bd R B e → bd R A e) → ∀ e, bd R A e → bd R B e
def Tight (R : Graph V) (n : Nat) (A : Cut V) :=
  FiniteSet (bd R A) ∧ cardS (bd R A) = n ∧ Minimal R A
def splits (A B : Cut V) := ∃ x y, A x ∧ A y ∧ B x ≠ B y
def crosses (A B : Cut V) := splits A B ∧ splits (compl A) B
variable {R : Graph V} {A B : Cut V} {n : Nat}

@[simp] theorem cc (A : Cut V) : compl (compl A) = A := by funext x; simp [compl]
@[simp] theorem bd_not (R : Graph V) (A : Cut V) : bd R (compl A) = bd R A := by
  funext e; apply propext; simp only [bd,compl]; grind
theorem bySep (h : Conn R) {x y : V} (d : A x ≠ A y) : ∃ e, bd R A e := by
  apply h
  · by_cases hx : A x
    · exact ⟨_,hx⟩
    · exact ⟨y,by grind⟩
  · by_cases hx : A x
    · exact ⟨y,by grind⟩
    · exact ⟨_,hx⟩

/-- A finite path certificate, also valid after deleting edges. -/
theorem path_or_cut (R : Graph V) (x y : V) :
    (∃ l : List (Edge V), ∀ C : Cut V, C x ≠ C y → ∃ e ∈ l, bd R C e) ∨
    (∃ A : Cut V, A x ≠ A y ∧ ∀ e, ¬ bd R A e) := by
  classical
  let p := fun z => ∃ l : List (Edge V), ∀ C : Cut V, C x ≠ C z → ∃ e ∈ l, bd R C e
  by_cases hy : p y
  · exact .inl hy
  have hx : p x := ⟨[],by simp⟩
  have step : ∀ a b, (R a b ∨ R b a) → p a → p b := by
    rintro a b h ⟨l,k⟩
    refine ⟨(a,b)::(b,a)::l,?_⟩
    intro C ne
    by_cases e : C x = C a
    · rcases h with h|h
      · exact ⟨(a,b),by simp,h,by simp; grind⟩
      · exact ⟨(b,a),by simp,h,by simp; grind⟩
    obtain ⟨f,hf,t⟩ := k C e
    exact ⟨f,by simp [hf],t⟩
  exact .inr ⟨p,fun eq => hy (Eq.mp eq hx),fun e h => h.2 (propext
    ⟨step _ _ (.inl h.1),step _ _ (.inr h.1)⟩)⟩

theorem path (h : Conn R) (x y : V) :
    ∃ l : List (Edge V), ∀ C : Cut V, C x ≠ C y → ∃ e ∈ l, bd R C e := by
  rcases path_or_cut R x y with l|⟨A,d,k⟩
  · exact l
  obtain ⟨e,he⟩ := bySep h d
  exact (k e he).elim

theorem determined (h : Conn R) (a : ∃ e, bd R A e) (eq : bd R A = bd R B) :
    B = A ∨ B = compl A := by
  obtain ⟨e,_⟩ := a
  have same : ∀ x, (A x = B x) = (A e.1 = B e.1) := by
    intro x
    apply Classical.byContradiction
    intro bad
    obtain ⟨f,hf,d⟩ := bySep (A := fun z => A z = B z) h bad
    have u := iff_of_eq (congrFun eq f)
    simp only [bd,hf,true_and] at u
    grind
  by_cases k : A e.1 = B e.1
  · left; funext x; exact Eq.symm (by rw [same x]; exact k)
  · right; funext x; have := same x; unfold compl; grind

theorem tightAround (h : Conn R) (n : Nat) (e : Edge V) :
    FiniteSet (fun A => Tight R n A ∧ bd R A e) := by
  classical
  let eligible := fun (s : Edge V → Prop) (A : Cut V) => Tight R n A ∧ ∀ f, s f → bd R A f
  suffices ∀ k : Nat, ∀ s : Edge V → Prop, FiniteSet s → s e → n < cardS s + k →
      FiniteSet (eligible s) by
    apply fin_sub (this (n+1) (fun f => f = e) ⟨[e],by simp⟩ rfl (by omega))
    exact fun A a => ⟨a.1,fun f eq => eq.symm ▸ a.2⟩
  intro k
  induction k with
  | zero =>
    intro s fs se hn
    refine ⟨[],?_⟩
    rintro A ⟨⟨fa,eq,_⟩,sub⟩
    have := card_mono fa sub
    omega
  | succ k ih =>
    intro s fs se hn
    let R' := fun x y => R x y ∧ ¬ s (x,y)
    rcases path_or_cut R' e.1 e.2 with ⟨l,hl⟩|⟨C,ne,none⟩
    · let J := l.filter fun f => decide (¬ s f)
      let ext := fun f d => s d ∨ d = f
      have aux : ∀ f ∈ J, FiniteSet (eligible (ext f)) := by
        intro f hf
        have nf := of_decide_eq_true (List.mem_filter.mp hf).2
        have ff : FiniteSet (ext f) := fin_add fs (show FiniteSet (fun d => d = f) from ⟨[f],by simp⟩)
        have lt := card_lt (p := s) ff (fun d hd => .inl hd) (x := f) (.inr rfl) nf
        exact ih _ ff (.inl se) (by omega)
      apply fin_sub (combine J (fun f => eligible (ext f)) aux)
      rintro A ⟨ta,sub⟩
      obtain ⟨f,hf,⟨r,ns⟩,d⟩ := hl A (sub _ se).2
      refine ⟨f,List.mem_filter.mpr ⟨hf,decide_eq_true ns⟩,ta,?_⟩
      intro g hg
      rcases hg with k|rfl
      · exact sub _ k
      · exact ⟨r,d⟩
    · have non := bySep h ne
      refine ⟨[C,compl C],?_⟩
      rintro A ⟨ta,sub⟩
      have le : ∀ f, bd R C f → bd R A f := by
        intro f hf
        apply sub
        exact Classical.byContradiction (fun nf => none f ⟨⟨hf.1,nf⟩,hf.2⟩)
      have rev := ta.2.2 C non le
      have eq : bd R C = bd R A := funext fun f => propext ⟨le f,rev f⟩
      simpa using determined h non eq

theorem splitEdge (h : Conn R) (m : Minimal R A) (s : splits A B) :
    ∃ e, bd R B e ∧ A e.1 ∧ A e.2 := by
  classical
  obtain ⟨x,y,hx,hy,d⟩ := s
  apply Classical.byContradiction
  intro no
  have sub : ∀ e, bd R (inter A B) e → bd R A e := by
    rintro e ⟨r,k⟩
    have hn : ¬ (B e.1 ≠ B e.2 ∧ A e.1 ∧ A e.2) := fun u => no ⟨e,⟨r,u.1⟩,u.2⟩
    unfold inter at k
    exact ⟨r,by grind⟩
  have eq := m _ (bySep h (A := inter A B) (x := x) (y := y) (by simp [inter,hx,hy,d])) sub
  have u := determined (A := inter A B) h (bySep h (x := x) (y := y)
    (by simp [inter,hx,hy,d])) (funext fun e => propext ⟨sub e,eq e⟩)
  rcases u with e|e <;> have ex := congrFun e x <;> have ey := congrFun e y <;>
    simp only [inter,compl] at ex ey <;> grind

theorem four : crosses A B ↔ ∀ i j : Prop, ∃ x, A x = i ∧ B x = j := by
  classical
  constructor
  · rintro ⟨⟨x,y,hx,hy,d⟩,⟨z,w,hz,hw,e⟩⟩ i j
    unfold compl at hz hw
    by_cases hi : i
    · by_cases h : B x = j
      · exact ⟨x,by grind,h⟩
      · exact ⟨y,by grind,by grind⟩
    · by_cases h : B z = j
      · exact ⟨z,by grind,h⟩
      · exact ⟨w,by grind,by grind⟩
  · intro h
    obtain ⟨a,ha,ka⟩ := h True True
    obtain ⟨b,hb,kb⟩ := h True False
    obtain ⟨c,hc,kc⟩ := h False True
    obtain ⟨d,hd,kd⟩ := h False False
    exact ⟨⟨a,b,by grind,by grind,by grind⟩,⟨c,d,by simp [compl,hc],by simp [compl,hd],by grind⟩⟩

theorem sym (h : crosses A B) : crosses B A :=
  four.mpr fun i j => by obtain ⟨x,a,b⟩ := four.mp h j i; exact ⟨x,b,a⟩
@[simp] theorem notCross (A : Cut V) : ¬ crosses A A := by
  rintro ⟨⟨_,_,h,k,e⟩,_⟩; grind
@[simp] theorem flip (A B : Cut V) : crosses (compl A) B ↔ crosses A B := by
  simp [crosses,and_comm]
@[simp] theorem flip' (A B : Cut V) : crosses A (compl B) ↔ crosses A B :=
  ⟨fun h => sym ((flip _ _).mp (sym h)),fun h => sym ((flip _ _).mpr (sym h))⟩

theorem tightCross (h : Conn R) (fin : FiniteSet (bd R A)) (n : Nat) :
    FiniteSet (fun B => Tight R n B ∧ crosses A B) := by
  classical
  have aux : ∀ x y : V, FiniteSet (fun B => Tight R n B ∧ B x ≠ B y) := by
    intro x y
    obtain ⟨l,hl⟩ := path h x y
    apply fin_sub (combine l (fun e C => Tight R n C ∧ bd R C e) (fun e _ => tightAround h n e))
    rintro B ⟨t,d⟩
    obtain ⟨e,he,k⟩ := hl B d
    exact ⟨_,he,t,k⟩
  apply fin_sub (fin_bi fin (fun e B => ∃ f, bd R A f ∧ Tight R n B ∧ B e.1 ≠ B f.1)
    (fun e _ => fin_bi fin _ (fun f _ => aux e.1 f.1)))
  rintro B ⟨t,c⟩
  obtain ⟨e,he,u,_⟩ := splitEdge h t.2.2 (sym c).1
  have m : Minimal R (compl B) := by unfold Minimal; rw [bd_not]; exact t.2.2
  obtain ⟨f,hf,v,_⟩ := splitEdge h m (sym c).2
  exact ⟨e,he,f,hf,t,fun eq => v (Eq.mp eq u)⟩

end Kropholler.Cuts
