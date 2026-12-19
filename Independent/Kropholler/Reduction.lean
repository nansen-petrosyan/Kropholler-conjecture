import Kropholler.Minimal
namespace Kropholler
open Grp
variable {G : Type u} [Grp G] {H P : Sub G} {A B : G → Prop}
local postfix:max "⁻" => Grp.inverse

/-- Generation by words from a finite symmetric list. -/
inductive Word (S : List G) : G → Prop where
  | empty : Word S 1
  | snoc {x s} : Word S x → s ∈ S → Word S (x*s)

def Generates (S : List G) : Prop := ∀ x, Word S x

theorem Generates.connected {S : List G} (gen : Generates S) : Connected S := by
  rintro X ⟨x,hx⟩ ⟨y,hy⟩
  apply Classical.byContradiction
  intro no
  have aux : ∀ z, Word S z → X (x*z) := by
    intro z hz
    induction hz with
    | empty => simpa using hx
    | @snoc t s _ hs ih =>
      rw [← assoc]
      exact Classical.byContradiction fun miss =>
        no ⟨s,hs,x*t,fun eq => miss (eq.mp ih)⟩
  exact hy (by simpa using aux _ (gen (x⁻ * y)))

theorem conj_intersection (x : G) {K : Sub G} (h : Intersection H K) :
    Intersection H (conj x K) := by
  induction h with
  | single g =>
    have e : conj x (conj g H) = conj (x*g) H := by
      apply sub_ext
      intro y
      change (g⁻ * (x⁻ * y * x) * g ∈ H) ↔ ((x*g)⁻ * y * (x*g) ∈ H)
      simp [assoc]
    rw [e]; exact .single _
  | @both J K _ _ a b =>
    have e : conj x (meet J K) = meet (conj x J) (conj x K) :=
      sub_ext (fun _ => Iff.rfl)
    rw [e]; exact .both a b

def SmallCorners (P : Sub G) (B : G → Prop) : Prop :=
  ∀ (g : G) (E : G → Prop), side B E → ¬ tr g E 1 → ¬ Pre P (conj g P) →
    ((¬ Pre (conj g P) P) → ∀ D, side B D → ¬ D g →
        RelFin (meet P (conj g P)) (inter D (tr g E))) ∧
    (Pre (conj g P) P → RelFin (meet P (conj g P)) (inter B (tr g E)) ∨
        RelFin (meet P (conj g P)) (inter (compl B) (tr g E)))

/-- The output of the algebraic descent and identification of the subgroup.
No coset decomposition, rank, or corner conclusion is taken as input. -/
theorem reduction (S : List G) (gen : Generates S) (H : Sub G) (A : G → Prop)
    (le : leftInv H A) (ri : rightInv H A) (al : almost H A) (pr : proper H A) :
    ∃ (P : Sub G) (B : G → Prop), Admissible H A P B ∧ rightInv H B ∧
      SmallCorners P B ∧ ∃ K, Intersection H K ∧ Comm P K := by
  obtain ⟨b,P,B,r,m⟩ := chooseMinimum S gen.connected le ri al pr
  refine ⟨P,B,m.adm,m.adm.alg.right ri,?_,?_⟩
  · intro g E he miss ne
    exact ⟨fun rev D hd avoid => m.incomparable hd he g miss avoid ne rev,
      fun rev => m.comparable he g miss ne rev⟩
  · obtain ⟨⟨g,a⟩,ha⟩ := List.exists_mem_of_ne_nil r.top (by
      have := r.pos; intro e; rw [e] at this; contradiction)
    exact ⟨a.stab,conj_intersection a.rep (m.types a.P a.ok),
      topComm r m.adm.left m.adm.ai _ _ ha⟩
end Kropholler
