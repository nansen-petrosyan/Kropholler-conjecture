import Kropholler.DualGraph
namespace Kropholler
open Grp Orientation Cuts Walls
local postfix:max "⁻" => Grp.inverse
variable {G : Type u} [Grp G] {V : Type v} {P Q H : Sub G}

theorem Pre.transport (h : Pre P Q) (g : G) : Pre (conj g P) (conj g Q) := by
  obtain ⟨l,k⟩ := h
  apply recenter (l.map fun a => g*a*g⁻)
  intro x hx
  obtain ⟨a,m,_,u⟩ := k (g⁻*x*g) hx
  refine ⟨_,List.mem_map.mpr ⟨_,m,rfl⟩,?_⟩
  change g⁻*((g*a*g⁻)⁻*x)*g ∈ Q
  simpa [lc,assoc] using u

theorem Comm.transport (h : Comm P Q) (g : G) : Comm (conj g P) (conj g Q) :=
  ⟨h.1.transport g,h.2.transport g⟩

variable {T : Act G V} {A : Cut V}
def sides (T : Act G V) (A D : Cut V) := ∃ a, same (T.sets.go a A) D
structure System (T : Act G V) (A : Cut V) : Prop where
  non : (∃ x, A x) ∧ (∃ x, ¬ A x)
  fin : ∀ x y, FiniteSet (fun D => sides T A D ∧ D x ≠ D y)
namespace System
variable (s : System T A)
def walls (s : System T A) : Walls V where
  has := sides T A
  co D h := by
    obtain ⟨a,rfl|rfl⟩ := h
    · exact ⟨a,.inr rfl⟩
    · exact ⟨a,.inl (cc _)⟩
  non D h := by
    obtain ⟨x,p⟩ := s.non.1
    obtain ⟨y,q⟩ := s.non.2
    obtain ⟨a,rfl|rfl⟩ := h
    · exact ⟨T.go a x,by simpa⟩
    · exact ⟨T.go a y,by simpa [compl]⟩
  finite := s.fin
theorem has (g : G) : s.walls.has (T.sets.go g A) := ⟨g,.inl rfl⟩
theorem base : s.walls.has A := ⟨1,.inl (T.sets.id _).symm⟩
theorem stable : s.walls.Stable T := by
  rintro a D ⟨b,rfl|rfl⟩
  · exact ⟨a*b,.inl (T.sets.mul _ _ _).symm⟩
  · exact ⟨a*b,.inr (by rw [T.co,T.sets.mul])⟩
abbrev act := action s.stable
theorem locate {e : Edge s.walls.Node} (he : s.walls.link e.1 e.2) :
    ∃ a, bd s.walls.link (s.walls.half (T.sets.go a A)) e := by
  obtain ⟨D,h,k,_⟩ := id he
  have d : e.1.take D ≠ e.2.take D := fun eq => k (eq ▸ h)
  obtain ⟨a,rfl|rfl⟩ := e.1.valid D h
  · exact ⟨a,he,d⟩
  · exact ⟨a,he,by simpa using co_diff d⟩
theorem stab_half : s.act.sets.stab (s.walls.half A) = T.sets.stab A := by
  apply sub_ext; intro a
  rw [Act.mem,Act.mem,act,half_go]
  constructor
  · intro h
    funext x
    have u := congrFun h (s.walls.point x)
    change (s.walls.has _ ∧ T.sets.go a A x) = (s.walls.has A ∧ A x) at u
    simpa [s.has a,s.base] using u
  · intro e; rw [e]
end System

theorem cut_edge {T : Symmetry G V} {e : Edge V} (f : FiniteSet (bd T.adj A))
    (h : bd T.adj A e) : Pre (T.sets.stab A) (T.pairs.stab e) := by
  apply T.toAct.pairs.pre
  apply fin_sub f
  rintro _ ⟨a,k,rfl⟩
  have z := (T.bound_go a _ _).mpr h
  rw [T.toAct.sets.mem.mp k] at z
  exact z


namespace System
variable (s : System T A)
theorem edge_comm (f : FiniteSet (bd s.walls.link (s.walls.half A)))
    {e : Edge s.walls.Node} (he : s.walls.link e.1 e.2) :
    ∃ a, Comm (s.act.pairs.stab e) (conj a (T.sets.stab A)) := by
  obtain ⟨a,ha⟩ := s.locate he
  let R := dual s.stable s.non.1.choose
  let d := s.act.pairs.go a⁻ e
  have h : bd R.adj (s.walls.half A) d := by
    apply (R.bound_go a _ _).mp
    change bd s.walls.link (s.act.sets.go a _) (s.act.pairs.go a (s.act.pairs.go a⁻ e))
    rw [Act.redo,act,half_go]; exact ha
  have c : Comm (s.act.pairs.stab d) (T.sets.stab A) := by
    refine ⟨?_,by rw [← s.stab_half]; exact cut_edge (T := R) f h⟩
    apply T.sets.pre
    refine ⟨[A,compl A],?_⟩
    rintro _ ⟨g,k,rfl⟩
    have z := (R.bound_go g _ _).mpr h
    change bd s.walls.link (s.act.sets.go g _) (s.act.pairs.go g d) at z
    rw [s.act.pairs.mem.mp k,act,half_go] at z
    have u : same A (T.sets.go g A) := link_flip h.1 h.2 z.2
    simpa [same] using u
  have z := c.transport a
  rw [← s.act.pairs.stab_go,show s.act.pairs.go a d = e from s.act.pairs.redo _ _] at z
  exact ⟨a,z⟩
end System
end Kropholler
