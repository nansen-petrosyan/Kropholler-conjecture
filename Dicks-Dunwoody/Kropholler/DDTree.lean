import Kropholler.Separation
namespace Kropholler.V19
open Grp Orientation Cuts Walls Seed
local postfix:max "⁻" => Grp.inverse
variable {G : Type u} [Grp G] {V : Type v} {P H : Sub G}

variable {T : Act G V} {A : Cut V}
theorem dualSep (s : System T A) (x : V) : finiteSep s.act (s.walls.half A) := by
  intro u v
  apply fin_sub (fin_image (fin_add (finite_diff u v x) (finite_diff v u x)) s.walls.half)
  rintro _ ⟨⟨g,rfl⟩,ne⟩
  rw [System.act,half_go] at ne ⊢
  refine ⟨_,?_,rfl⟩
  change u.take (T.sets.go g A) ≠ v.take (T.sets.go g A) at ne
  grind

def DicksDunwoody (G : Type u) [Grp G] :=
  ∀ (V : Type u) (T : Symmetry G V), (∀ x, ¬ T.adj x x) →
    (∀ x y, T.adj x y → T.adj y x) → DD T

theorem dualTree {V : Type u} {T : Act G V} {A : Cut V}
    (dd : DicksDunwoody G) (s : System T A) (x : V)
    (le : Below P (T.sets.stab A)) (pre : Pre (T.sets.stab A) P)
    (pr : proper P (fun a => A (T.go a x)))
    (fin : FiniteSet (fun v => ∃ h, h ∈ H ∧ T.go h x = v))
    (cross : FiniteSet (fun E => s.walls.has E ∧ crosses A E)) :
    ∃ K, TreeSplitting H K ∧ Comm K P := by
  let R := dual s.stable x
  let D := s.walls.half A
  let v := s.walls.point x
  have d : DD R := dd _ R (by rintro u ⟨_,p,q,_⟩; exact q p) (fun _ _ => link_sym)
  have f : FiniteSet (bd R.adj D) := finite_boundary cross
  have g : finiteSep R.toAct D := dualSep s x
  have c : R.sets.stab D = T.sets.stab A := s.stab_half
  have prop : proper P (fun a => D (R.go a v)) := by
    have eq : (fun a => D (R.go a v)) = (fun a => A (T.go a x)) := by
      funext a
      change s.walls.half A ((action s.stable).go a (s.walls.point x)) = _
      rw [← point_go]
      exact propext (and_iff_right s.base)
    rw [eq]; exact pr
  have big := deepOrbit g v (by rw [c]; exact pre) prop
  obtain ⟨e,he⟩ := R.conn D big.1.ex big.2.ex
  have orbfin : FiniteSet (fun w => ∃ p, p ∈ P ∧ R.go p e.1 = w) := by
    apply fin_sub (fin_image f Prod.fst)
    rintro _ ⟨a,k,rfl⟩
    have u := (R.bound_go a _ _).mpr he
    have j : a ∈ R.sets.stab D := by rw [c]; exact le a k
    rw [R.toAct.sets.mem.mp j] at u
    exact ⟨_,u,rfl⟩
  have hfin : FiniteSet (fun w => ∃ h, h ∈ H ∧ R.go h v = w) := by
    apply fin_sub (fin_image fin s.walls.point)
    rintro _ ⟨a,k,rfl⟩
    exact ⟨_,⟨a,k,rfl⟩,point_go s.stable a x⟩
  have edges : ∀ e : Edge s.walls.Node, R.adj e.1 e.2 → ∃ a, Comm (R.pairs.stab e) (conj a P) := by
    intro b h
    obtain ⟨a,k⟩ := s.edge_comm f (e := b) h
    exact ⟨a,k.chain (Comm.transport ⟨pre,le.pre⟩ a)⟩
  obtain ⟨data⟩ := viaDD R d _ (fun a b => R.toAct.mul a b v) hfin edges _
    (smallBound g v _ orbfin) D big f
  obtain ⟨U,L,w,z,h,b⟩ := data.tree
  obtain ⟨a,k⟩ := data.comm
  rw [← b] at k
  have r := k.transport a⁻
  have i : conj a⁻ (conj a P) = P := by
    apply sub_ext; intro g
    change a⁻*(a⁻ ⁻*g*a⁻)*a ∈ P ↔ _
    simp [assoc]
  rw [i,← L.pairs.stab_go] at r
  exact ⟨_,⟨U,L,_,_,h.move a⁻,rfl⟩,r⟩
end Kropholler.V19
