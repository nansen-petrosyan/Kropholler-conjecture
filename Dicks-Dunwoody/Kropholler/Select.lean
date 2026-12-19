import Kropholler.Orbit
namespace Kropholler
open Grp Orientation Cuts Walls
local postfix:max "⁻" => Grp.inverse
variable {G : Type u} [Grp G] {V : Type v} {P Q H : Sub G}

structure NestedData (G : Type u) [Grp G] (V : Type v) (P H : Sub G) where
  T : Act G V
  A : Cut V
  sys : System T A
  nest : ∀ D E, sys.walls.has D → sys.walls.has E → ¬ crosses D E
  o : G → V
  eq : ∀ a b, o (a*b) = T.go a (o b)
  fin : FiniteSet (fun v => ∃ h, h ∈ H ∧ o h = v)
  deep : Deep (dustIdeal P o) A
  comm : ∃ a, Comm (T.sets.stab A) (conj a P)

namespace NestedData
variable (d : NestedData G V P H)
theorem large {C : Cut V} (big : Big (dustIdeal P d.o) C)
    :
    ¬ FiniteSet (fun D => ∃ x, C (d.o x) ∧ d.T.sets.go x⁻ d.A = D) := by
  rintro ⟨l,h⟩
  obtain ⟨a,u⟩ := d.comm
  apply big
  apply dust_of_fin u.1
  obtain ⟨x,hx⟩ : ∃ x, C (d.o x) := Classical.byContradiction fun bad =>
    big ⟨[],fun x hx => (bad ⟨x,hx⟩).elim⟩
  letI : Nonempty {x // C (d.o x)} := ⟨⟨x,hx⟩⟩
  obtain ⟨m,k⟩ := finite_reps (fun t : {x // C (d.o x)} => d.T.sets.go t.val⁻ d.A)
    l (fun t => h _ ⟨_,t.property,rfl⟩)
  refine ⟨m.map Subtype.val,?_⟩
  intro y hy
  obtain ⟨b,hb,eq⟩ := k ⟨y,hy⟩
  refine ⟨_,List.mem_map.mpr ⟨_,hb,rfl⟩,?_⟩
  change d.T.sets.go b.val⁻ d.A = d.T.sets.go y⁻ d.A at eq
  change d.T.sets.go (y*b.val⁻) d.A = _
  rw [Act.mul,eq,Act.redo]

theorem noFixed (X : d.sys.walls.Node) (fix : ∀ g, d.sys.act.go g X = X) : False := by
  have aux : ∀ x, X.take d.A ≠ d.A (d.o x) →
      X.take (d.T.sets.go x⁻ d.A) ≠ d.T.sets.go x⁻ d.A (d.o 1) := by
    intro x h
    change (d.sys.act.go x X).take d.A ≠ d.A (d.T.go x⁻ ⁻ (d.o 1))
    rwa [fix,inv_inv,← d.eq,right_unit]
  by_cases k : X.take d.A
  · apply d.large d.deep.2
    apply fin_sub (X.finite (d.o 1))
    rintro _ ⟨x,h,rfl⟩
    exact ⟨d.sys.has _,aux x (fun e => h (e ▸ k))⟩
  · apply d.large d.deep.1
    apply fin_sub (X.finite (d.o 1))
    rintro _ ⟨x,h,rfl⟩
    exact ⟨d.sys.has _,aux x (fun e => k (e.symm ▸ h))⟩
end NestedData
end Kropholler
