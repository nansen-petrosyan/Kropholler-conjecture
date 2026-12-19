import Kropholler.Subdivision
namespace Kropholler
open Grp Orientation Cuts Walls
local postfix:max "⁻" => Grp.inverse
variable {G : Type u} [Grp G] {V : Type v} {P Q H : Sub G}

theorem NestedData.tree (d : NestedData G V P H) :
    ∃ (U : Type v) (T : Act G U) (x y : U), OneEdge T x y H ∧
      T.pairs.stab (x,y) = d.T.sets.stab d.A := by
  obtain ⟨x,y,h⟩ := d.edge
  by_cases ex : ∃ a, d.R.go a x = y ∧ d.R.go a y = x
  · obtain ⟨a,r⟩ := ex
    obtain ⟨t,k⟩ := h.subdivision r
    exact ⟨_,_,_,_,t,k.trans h.stab⟩
  have ell := h.centre.resolve_right fun k => ex k.1
  refine ⟨_,d.R,x,y,⟨h.conn,⟨d.sys.walls.half d.A,h.2.1,h.2.2,?_⟩,d.noFixed,ell⟩,h.stab⟩
  intro g ne
  change (d.R.go g x).take d.A ≠ (d.R.go g y).take d.A at ne
  by_cases u : (d.R.go g x).take d.A
  · exact NestedData.across.unique ⟨(h.move g).1,u,by grind⟩ h
  have z := NestedData.across.unique (x := d.R.go g y) (y := d.R.go g x)
    ⟨link_sym (h.move g).1,by grind,u⟩ h
  exact (ex ⟨g,z.2,z.1⟩).elim

theorem OneEdge.move {T : Act G V} {x y : V} (h : OneEdge T x y H) (a : G) :
    OneEdge T (T.go a x) (T.go a y) H := by
  obtain ⟨D,p,q,k⟩ := h.bridge
  refine ⟨fun C eq => h.connected C (fun g => by simpa only [Act.mul,Act.undo] using eq (g*a⁻)),
    ⟨T.sets.go a D,by simpa,by simpa,?_⟩,h.moving,h.elliptic⟩
  intro g ne
  have r := k (a⁻*(g*a)) (by simp only [Act.mul]; exact ne)
  exact ⟨by simpa only [Act.mul,Act.redo] using congrArg (T.go a) r.1,
    by simpa only [Act.mul,Act.redo] using congrArg (T.go a) r.2⟩

def TreeSplitting (H K : Sub G) :=
  ∃ (V : Type u) (T : Act G V) (x y : V), OneEdge T x y H ∧ T.pairs.stab (x,y) = K

theorem replacementTree {S : List G} (gen : Generates S) {B : Cut G}
    (le : leftInv P B) (pr : proper P B) (ai : almost P B) (ri : RightFinite H B)
    (fin : FiniteSet (fun E => (∃ g, E = tr g B) ∧ Cross B E)) :
    ∃ K, TreeSplitting H K ∧ Comm K P := by
  obtain ⟨V,⟨d⟩⟩ := nestedReplacement gen le pr ai ri fin
  obtain ⟨U,T,x,y,h,e⟩ := d.tree
  obtain ⟨a,k⟩ := d.comm
  rw [← e] at k
  have r := k.transport a⁻
  have i : conj a⁻ (conj a P) = P := by
    apply sub_ext; intro g
    change a⁻*(a⁻ ⁻*g*a⁻)*a ∈ P ↔ _
    simp [assoc]
  rw [i,← T.pairs.stab_go] at r
  exact ⟨_,⟨U,T,_,_,h.move a⁻,rfl⟩,r⟩

theorem mainTree (S : List G) (gen : Generates S) (H : Sub G) (A : G → Prop)
    (le : leftInv H A) (ri : rightInv H A) (al : almost H A) (pr : proper H A) :
    ∃ K L, TreeSplitting H K ∧ Intersection H L ∧ Comm K L := by
  obtain ⟨P,B,_,p,q,r,s,t,L,i,c⟩ := finiteCrossingReplacement S gen H A le ri al pr
  obtain ⟨K,h,k⟩ := replacementTree gen p q r s t
  exact ⟨K,L,h,i,k.chain c⟩

theorem corollaryTree (S : List G) (gen : Generates S) (H : Sub G) (A : G → Prop)
    (ri : rightInv H A) (al : almost H A) (pr : proper H A) :
    ∃ K L, TreeSplitting H K ∧ Below L H ∧ Comm K L := by
  obtain ⟨P,B,u,p,q,r,s,t⟩ := ordinaryReplacement S gen H A ri al pr
  obtain ⟨K,h,k⟩ := replacementTree gen p q r s t
  exact ⟨K,P,h,u,k⟩
end Kropholler
