import Kropholler.Groups
namespace Kropholler
open Grp
variable {G : Type u} [Grp G]
local postfix:max "⁻" => Grp.inverse

/-- Lemma 2.2, indexed by a list of representative-subgroup pairs. -/
theorem cosetCover (K : Sub G) (x : G) (cs : List (G × Sub G))
    (cover : ∀ z, lc K x z → ∃ c ∈ cs, lc c.2 c.1 z) :
    ∃ c ∈ cs, Pre K c.2 ∧ ∃ z, lc K x z ∧ lc c.2 c.1 z := by
  classical
  let good := fun c : G × Sub G => ∃ z, lc K x z ∧ lc c.2 c.1 z
  let cs' := cs.filter (fun c => decide (good c))
  apply Classical.byContradiction
  intro no
  have inf : ∀ p ∈ cs'.map (fun c => c.2.holds), (leftMoves K).Escapes p := by
    intro p hp
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hp
    obtain ⟨mem,ht⟩ := List.mem_filter.mp hc
    exact escape_coset K c.2 (fun h => no ⟨c,mem,h,of_decide_eq_true ht⟩)
  obtain ⟨g,hg⟩ := (leftMoves K).avoid _ inf (cs.map (fun c => lc c.2 (x⁻ * c.1)))
  have hx : lc K x (x*g.val) := by simp [lc,g.property]
  obtain ⟨c,hc,h⟩ := cover _ hx
  have hmem : c ∈ cs' := List.mem_filter.mpr ⟨hc,decide_eq_true ⟨_,hx,h⟩⟩
  apply hg c.2.holds (List.mem_map.mpr ⟨_,hmem,rfl⟩)
  rw [move_coset]
  apply List.mem_map.mpr
  refine ⟨c,hc,lc_same ?_⟩
  simpa [lc,assoc] using h

/-- Avoid all other cosets simultaneously. -/
theorem detectPoint (K : Sub G) (x : G) (cs : List (G × Sub G))
    (maximal : ∀ c ∈ cs, Pre K c.2 → c.2 = K) :
    ∃ z, lc K x z ∧ ∀ c ∈ cs, lc c.2 c.1 z → lc c.2 c.1 = lc K x := by
  classical
  let bad := cs.filter fun c => decide (lc c.2 c.1 ≠ lc K x)
  by_cases cov : ∀ z, lc K x z → ∃ c ∈ bad, lc c.2 c.1 z
  · obtain ⟨c,hc,pre,z,hz,hit⟩ := cosetCover K x bad cov
    obtain ⟨mem,ne⟩ := List.mem_filter.mp hc
    apply False.elim
    apply of_decide_eq_true ne
    rw [lc_same hit,lc_same hz,maximal c mem pre]
  · simp only [Classical.not_forall, not_imp] at cov
    obtain ⟨z,hz,h⟩ := cov
    refine ⟨z,hz,?_⟩
    intro c hc hit
    exact Classical.byContradiction fun ne =>
      h ⟨c,List.mem_filter.mpr ⟨hc,decide_eq_true ne⟩,hit⟩

end Kropholler
