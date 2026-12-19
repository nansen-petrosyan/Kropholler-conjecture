import Kropholler.Reduction

namespace Kropholler
open Grp
local postfix:max "⁻" => Grp.inverse
variable {G : Type u} [Grp G] {S : List G} {P : Sub G} {B : G → Prop}

def Cross (X Y : G → Prop) : Prop :=
  ∀ D E, side X D → side Y E → ∃ x, D x ∧ E x

def Double (P : Sub G) (f g : G) : Prop :=
  ∃ p q, p ∈ P ∧ q ∈ P ∧ g = p*f*q

omit [Grp G] in
theorem away (A : G → Prop) (x : G) : ∃ D, side A D ∧ ¬ D x := by
  classical
  by_cases h : A x
  · exact ⟨compl A,.inr rfl,fun k => k h⟩
  · exact ⟨A,.inl rfl,h⟩

theorem exitEdge (gen : Generates S) (D : G → Prop) (h : ∃ x, D x) (k : ∃ y, ¬ D y) :
    ∃ s ∈ S, ∃ x, D x ∧ ¬ D (x*s) := by
  obtain ⟨x,hx⟩ := h
  obtain ⟨y,hy⟩ := k
  apply Classical.byContradiction
  intro no
  have aux : ∀ z, Word S z → D (x*z) := by
    intro z hz
    induction hz with
    | empty => simpa using hx
    | @snoc t s _ hs ih =>
      rw [← assoc]
      exact Classical.byContradiction fun hn => no ⟨s,hs,x*t,ih,hn⟩
  exact hy (by simpa using aux _ (gen (x⁻ * y)))

theorem side.delta_eq {D : G → Prop} (h : side B D) (s : G) : delta s D = delta s B := by
  rcases h with rfl | rfl
  · rfl
  · exact delta_compl _ _

theorem side.right {D : G → Prop} (h : side B D) (ri : rightInv P B) : rightInv P D := by
  rcases h with rfl | rfl
  · exact ri
  · exact fun x p hp => not_congr (ri x p hp)

theorem doubleBound (S : List G) (gen : Generates S) (P : Sub G) (B : G → Prop)
    (al : almost P B) (ri : rightInv P B) :
    ∃ F : List G, ∀ g, Cross B (tr g B) → ∃ f ∈ F, Double P f g := by
  let E := fun t => (al t).choose
  let qs := S.flatMap fun s => (E s).flatMap E
  have one : ∀ (g x s : G) (D T : G → Prop), s ∈ S → side B D → side B T →
      ¬ tr g T 1 → D x → tr g T x → ¬ D (x*s) →
      ∃ q ∈ qs, Double P q⁻ g := by
    intro g x s D T hs hd ht miss dx tx out
    have hz : delta s D x := fun e => out (e.mp dx)
    rw [hd.delta_eq] at hz
    obtain ⟨f,hf,hp⟩ := (al s).choose_spec _ hz
    let p := x*f⁻
    have hit : delta f (tr g T) p := by
      intro eq
      have h : tr g T p := eq.mpr (by simpa [p] using tx)
      apply miss
      simpa [tr] using (ht.right ri g⁻ p hp).mp h
    rw [delta_tr,ht.delta_eq] at hit
    obtain ⟨q,hq,hk⟩ := (al f).choose_spec _ hit
    refine ⟨q,List.mem_flatMap.mpr ⟨_,hs,List.mem_flatMap.mpr ⟨_,hf,hq⟩⟩,
      p,(g⁻*p*q⁻)⁻,hp,P.rev hk,?_⟩
    simp [assoc]
  refine ⟨qs ++ qs.map inverse,?_⟩
  intro g cr
  obtain ⟨D,hd,missD⟩ := away B g
  obtain ⟨T,ht,missT⟩ := away B (g⁻*1)
  have he : side (tr g B) (tr g T) := by
    rcases ht with rfl | rfl
    · exact .inl rfl
    · exact .inr rfl
  obtain ⟨s,hs,x,⟨dx,tx⟩,out⟩ := exitEdge gen (inter D (tr g T))
    (cr _ _ hd he) ⟨g,fun h => missD h.1⟩
  by_cases d : D (x*s)
  · have w : ¬ tr g⁻ D 1 := by simpa [tr] using missD
    have t : tr g⁻ D (g⁻*x) := by simpa [tr] using dx
    have u : ¬ T (g⁻*x*s) := by rw [assoc]; exact fun e => out ⟨d,e⟩
    obtain ⟨q,hq,p,r,hp,hr,e⟩ := one g⁻ (g⁻*x) s T D hs ht hd w tx t u
    exact ⟨q,List.mem_append.mpr (.inl hq),r⁻,p⁻,P.rev hr,P.rev hp,
      by simpa [assoc] using congrArg inverse e⟩
  · obtain ⟨q,hq,h⟩ := one g x s D T hs hd ht missT dx tx d
    exact ⟨_,List.mem_append.mpr (.inr (List.mem_map.mpr ⟨_,hq,rfl⟩)),h⟩

end Kropholler
