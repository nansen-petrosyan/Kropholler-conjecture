import Kropholler.Restricted
namespace Kropholler
open Grp Orientation Seed
variable {G : Type u} [Grp G] {S : List G} {P H : Sub G} {B A : G → Prop}
local postfix:max "⁻" => Grp.inverse

def recut (X : (G → Prop) → Prop) (B : G → Prop) (x : G) :=
  chosen X (tr x⁻ B)

theorem recut_left (X : (G → Prop) → Prop) (le : leftInv P B) :
    leftInv P (recut X B) := by
  intro p hp x
  unfold recut
  rw [inv_product,tr_mul,tr_fixed le (P.rev hp)]

theorem recut_tr (X : (G → Prop) → Prop) (g : G) :
    tr g (recut X B) = recut X (tr g B) := by
  funext x; simp only [tr,recut,inv_product,inv_inv,tr_mul]

theorem recut_error {X : (G → Prop) → Prop} (v : Vertex (wallTest B) X)
    (conn : Connected S) (al : almost P B) (pr : proper P B) :
    RelFin P (symmDiff (recut X B) B) := by
  classical
  obtain ⟨s,_,y,h⟩ := conn B pr.nonempty.1 pr.nonempty.2
  obtain ⟨l,hl⟩ := v.1
  apply RelFin.pieces l (fun D x => tr x⁻ B = D)
  · intro D _
    by_cases ex : ∃ z, tr z⁻ B = D
    · obtain ⟨z,rfl⟩ := ex
      let t := z⁻*y
      have hy : delta s (tr z⁻ B) t := by rw [delta_tr]; simpa [tr,t] using h
      obtain ⟨fs,fin⟩ := al s
      refine ⟨fs.map (fun f => f*t⁻),?_⟩
      intro x hx
      rw [← hx,delta_tr] at hy
      obtain ⟨f,hf,k⟩ := fin _ hy
      exact ⟨_,List.mem_map.mpr ⟨_,hf,rfl⟩,by simpa [rc,assoc] using k⟩
    · exact ⟨[],fun x hx => (ex ⟨_,hx⟩).elim⟩
  · intro x hx
    have eq : tr x⁻ B 1 = B x := by simp [tr]
    refine ⟨_,hl _ ?_,rfl⟩
    unfold symmDiff recut chosen at hx
    rw [eq] at hx
    grind

theorem near_proper (h : RelFin P (symmDiff A B)) (pr : proper P B) : proper P A := by
  constructor
  · intro f
    apply pr.1
    apply (h.join f).sub
    intro x; unfold union symmDiff; grind
  · intro f
    apply pr.2
    apply (h.join f).sub
    intro x; unfold union symmDiff; grind

theorem near_almost (h : RelFin P (symmDiff A B)) (al : almost P B) : almost P A := by
  intro s
  apply ((h.join (al s)).join (h.right s⁻)).sub
  intro x
  simp only [union,symmDiff,delta,inv_inv]
  grind

theorem chosen_compl {X : (G → Prop) → Prop} {D : G → Prop}
    (v : Vertex (wallTest B) X) (d : WallSide B D) :
    chosen X (compl D) ↔ ¬ chosen X D := by
  have c : WallSide B (compl D) := by
    obtain ⟨g,h⟩ := d
    refine ⟨g,?_⟩
    rcases h with rfl | rfl
    · exact .inr rfl
    · exact .inl (by funext x; simp [compl])
  obtain ⟨x,h,k⟩ := (v.2 _ _).2 d c
  exact k.symm.trans (not_congr h)

theorem liftSide {X : (G → Prop) → Prop} (v : Vertex (wallTest B) X)
    {D U : G → Prop} (d : WallSide B D) (u : side (recut X D) U) :
    ∃ E, side D E ∧ U = recut X E := by
  rcases u with rfl | rfl
  · exact ⟨_,.inl rfl,rfl⟩
  · exact ⟨_,.inr rfl,funext fun x => propext (chosen_compl v (d.move x⁻)).symm⟩

theorem recut_full {cs : List (Seed P B)} {X : (G → Prop) → Prop}
    (h : Clear cs X) (le : leftInv P B) (al : almost P B) {g : G}
    (cr : Cross (recut X B) (tr g (recut X B))) : Full cs B (tr g B) := by
  rw [recut_tr] at cr
  intro D E hd he
  have wd : WallSide B D := ⟨1,by rw [tr_one]; exact hd⟩
  have we : WallSide B E := ⟨g,he⟩
  have s : ∀ V U, WallSide B V → side V U → side (recut X V) (recut X U) := by
    intro V U hv hu
    rcases hu with rfl | rfl
    · exact .inl rfl
    · exact .inr (funext fun x => propext (chosen_compl h.1 (hv.move x⁻)))
  obtain ⟨x,u,v⟩ := cr _ _ (s B D ⟨1,by rw [tr_one]; exact .inl rfl⟩ hd)
    (s _ E ⟨g,.inl rfl⟩ he)
  exact ⟨_,clear_move le al x h,(move_chosen x wd).mpr u,(move_chosen x we).mpr v⟩

theorem finite_cross {cs : List (Seed P B)} {X : (G → Prop) → Prop}
    (h : Clear cs X) (le : leftInv P B) (al : almost P B)
    (fin : FiniteSet (fun D => (∃ g, D = tr g B) ∧ Full cs B D)) :
    FiniteSet (fun D => (∃ g, D = tr g (recut X B)) ∧ Cross (recut X B) D) := by
  obtain ⟨l,hl⟩ := fin
  refine ⟨l.map (recut X),?_⟩
  rintro D ⟨⟨g,rfl⟩,cr⟩
  exact List.mem_map.mpr ⟨_,hl _ ⟨⟨g,rfl⟩,recut_full h le al cr⟩,(recut_tr X g).symm⟩

def RightFinite (H : Sub G) (A : G → Prop) :=
  FiniteSet (fun D => ∃ h, h ∈ H ∧ D = fun x => A (x*h))

theorem finite_right {X : (G → Prop) → Prop} (ri : rightInv H B)
    (fin : FiniteOrbit (leftMoves H) X) : RightFinite H (recut X B) := by
  obtain ⟨l,hl⟩ := fin
  refine ⟨l.map (fun Y => recut Y B),?_⟩
  rintro D ⟨h,hh,rfl⟩
  refine List.mem_map.mpr ⟨_,hl ⟨h,hh⟩,?_⟩
  funext x
  apply propext
  unfold recut
  rw [push_chosen ri _ X (show WallSide B (tr x⁻ B) from ⟨_,.inl rfl⟩),inv_product,tr_mul]

/-- Finite-crossing replacement. Only finitely many distinct translates of
the new set cross it, and its right H-translation orbit is finite. -/
theorem finiteCrossingReplacement (S : List G) (gen : Generates S) (H : Sub G) (A : G → Prop)
    (le : leftInv H A) (ri : rightInv H A) (al : almost H A) (pr : proper H A) :
    ∃ (P : Sub G) (D : G → Prop), Below P H ∧ leftInv P D ∧ proper P D ∧
      almost P D ∧ RightFinite H D ∧
      FiniteSet (fun E => (∃ g, E = tr g D) ∧ Cross D E) ∧
      ∃ K, Intersection H K ∧ Comm P K := by
  obtain ⟨P,B,cs,adm,rb,ty,_,⟨X,h,orb⟩,fin⟩ := restricted S gen H A le ri al pr
  have err := recut_error h.1 gen.connected adm.ai adm.prop
  exact ⟨P,recut X B,adm.le,recut_left X adm.left,near_proper err adm.prop,
    near_almost err adm.ai,finite_right rb orb,finite_cross h adm.left adm.ai fin,ty⟩

end Kropholler
