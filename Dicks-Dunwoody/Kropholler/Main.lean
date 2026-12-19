import Kropholler.BassSerre
namespace Kropholler
open Grp Orientation Cuts Walls
local postfix:max "⁻" => Grp.inverse
variable {G : Type u} [Grp G] {V : Type v} {P Q H : Sub G}

universe w
/-- Orbit fibres are precisely left cosets. This applies both to T and to T.pairs. -/
theorem Act.cosets (T : Act G V) (v : V) (a b : G) :
    T.go a v = T.go b v ↔ lc (T.stab v) a b := by
  refine ⟨OneEdge.diffMem,?_⟩
  intro k
  have e : T.go (a⁻*b) v = v := k
  simpa only [T.mul,T.redo] using congrArg (T.go a) e.symm

theorem OneEdge.vertices {T : Act G V} {x y : V} (h : OneEdge T x y H) (v : V) :
    ∃ a, T.go a x = v ∨ T.go a y = v := by
  let D := fun z => ∃ a, T.go a x = z ∨ T.go a y = z
  have e : ∀ a, D (T.go a x) = D (T.go a y) :=
    fun a => propext (iff_of_true ⟨a,.inl rfl⟩ ⟨a,.inr rfl⟩)
  exact Eq.mp (h.connected D e x v) ⟨1,.inl (T.id _)⟩

/-- The geometric and algebraic conclusions use the same oriented edge. -/
def Splitting (H K : Sub G) :=
  ∃ (V : Type u) (T : Act G V) (x y : V), OneEdge T x y H ∧ T.pairs.stab (x,y) = K ∧
    (∀ v, ∃ a, T.go a x = v ∨ T.go a y = v) ∧
    ((¬ (∃ t, T.go t x = y)) ∧ Amalgam.{w} (T.stab x) (T.stab y) K ∨
      ∃ t, T.go t x = y ∧ HNN.{w} (T.stab x) K t)

theorem bassSerre {K : Sub G} (s : TreeSplitting H K) : Splitting.{w} H K := by
  obtain ⟨V,T,x,y,h,rfl⟩ := s
  refine ⟨V,T,x,y,h,rfl,h.vertices,?_⟩
  by_cases p : ∃ t, T.go t x = y
  · obtain ⟨t,k⟩ := p
    exact .inr ⟨t,k,h.hnn k⟩
  exact .inl ⟨p,h.amalgam p⟩

end Kropholler
