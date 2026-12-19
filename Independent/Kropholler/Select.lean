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

theorem selectNested (T : Symmetry G V) (o : G → V)
    (eq : ∀ a b, o (a*b) = T.go a (o b))
    (fin : FiniteSet (fun v => ∃ h, h ∈ H ∧ o h = v))
    (edges : ∀ e : Edge V, T.adj e.1 e.2 → ∃ a, Comm (T.pairs.stab e) (conj a P))
    (ex : ∃ D, Deep (dustIdeal P o) D ∧ FiniteSet (bd T.adj D)) :
    Nonempty (NestedData G V P H) := by
  obtain ⟨A,ha⟩ := chooseBest ex
  obtain ⟨n,lo,ga,_⟩ := ha.optimal
  have inv := dustInv T P o eq
  have tight : ∀ D, sides T.toAct A D → Tight T.adj n D := by
    rintro D ⟨a,rfl|rfl⟩
    · exact (Symmetry.good_move inv ga a).tight lo
    · exact (Symmetry.good_move inv ga a).flipSide.tight lo
  have s : System T.toAct A := by
    refine ⟨⟨ga.1.1.ex,ga.1.2.ex⟩,?_⟩
    intro x y
    obtain ⟨l,k⟩ := path T.conn x y
    apply fin_sub (combine l _ (fun e _ => tightAround T.conn n e))
    rintro D ⟨d,z⟩
    obtain ⟨e,m,h⟩ := k D z
    exact ⟨e,m,tight D d,h⟩
  refine ⟨T.toAct,A,s,?_,o,eq,fin,ga.1,?_⟩
  · rintro D E ⟨a,rfl|rfl⟩ ⟨b,rfl|rfl⟩ <;>
      simpa using nested T.conn (Symmetry.best_move inv ha a) (Symmetry.best_move inv ha b)
  obtain ⟨e,he⟩ := T.conn A ga.1.1.ex ga.1.2.ex
  obtain ⟨a,k⟩ := edges e he.1
  refine ⟨a,Comm.chain ⟨cut_edge (T := T) ga.2.1 he,?_⟩ k⟩
  apply T.toAct.sets.pre
  apply fin_sub (tightAround T.conn n e)
  rintro _ ⟨g,h,rfl⟩
  refine ⟨tight _ ⟨g,.inl rfl⟩,?_⟩
  have z := (T.bound_go g _ _).mpr he
  rwa [T.toAct.pairs.mem.mp h] at z

theorem nestedReplacement {S : List G} (gen : Generates S) {B : Cut G}
    (le : leftInv P B) (pr : proper P B) (ai : almost P B) (ri : RightFinite H B)
    (fin : FiniteSet (fun E => (∃ g, E = tr g B) ∧ Cross B E)) :
    ∃ V : Type u, Nonempty (NestedData G V P H) := by
  let s := base_system le ai pr
  have f := base_boundary s fin
  refine ⟨s.walls.Node,selectNested (dual s.stable 1) s.walls.point
    (fun a b => point_go s.stable a b) (finite_points s ri) ?_ ⟨s.walls.half B,?_,f⟩⟩
  · intro e he
    obtain ⟨a,k⟩ := s.edge_comm f (e := e) he
    exact ⟨a,k.chain ((base_comm gen le ai pr).transport a)⟩
  · change ¬ Dust P (fun x => s.walls.has B ∧ B x) ∧ ¬ Dust P (fun x => ¬ (s.walls.has B ∧ B x))
    simp only [s.base,true_and]
    exact ⟨notDust ai pr.1,notDust (B := compl B) (fun t => by rw [delta_compl]; exact ai t) pr.2⟩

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
