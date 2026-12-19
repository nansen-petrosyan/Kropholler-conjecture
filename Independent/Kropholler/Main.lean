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

/-- Main theorem, with an edge chosen in the commensurability class
of a subgroup of H as well as of a finite intersection. -/
theorem mainStrong (S : List G) (gen : Generates S) (H : Sub G) (A : G → Prop)
    (le : leftInv H A) (ri : rightInv H A) (al : almost H A) (pr : proper H A) :
    ∃ K L P, Splitting.{w} H K ∧ Intersection H L ∧ Comm K L ∧ Below P H ∧ Comm K P := by
  obtain ⟨P,B,u,p,q,r,s,t,L,i,c⟩ := finiteCrossingReplacement S gen H A le ri al pr
  obtain ⟨K,h,k⟩ := replacementTree gen p q r s t
  exact ⟨K,L,P,bassSerre h,i,k.chain c,u,k⟩

theorem mainTheorem (S : List G) (gen : Generates S) (H : Sub G) (A : G → Prop)
    (le : leftInv H A) (ri : rightInv H A) (al : almost H A) (pr : proper H A) :
    ∃ K L, Splitting.{w} H K ∧ Intersection H L ∧ Comm K L := by
  obtain ⟨K,L,_,h,i,c,_⟩ := mainStrong.{w} S gen H A le ri al pr
  exact ⟨K,L,h,i,c⟩

/-- Corollary for AH=A, and hence also for HAH=A. -/
theorem kropholler (S : List G) (gen : Generates S) (H : Sub G) (A : G → Prop)
    (ri : rightInv H A) (al : almost H A) (pr : proper H A) :
    ∃ K P, Splitting.{w} H K ∧ Below P H ∧ Comm K P := by
  obtain ⟨K,P,h,u,c⟩ := corollaryTree S gen H A ri al pr
  exact ⟨K,P,bassSerre h,u,c⟩
end Kropholler
