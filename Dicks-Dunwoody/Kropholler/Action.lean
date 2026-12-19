import Kropholler.Ideal
namespace Kropholler
open Grp Orientation Cuts
local postfix:max "⁻" => Grp.inverse
variable {G : Type u} [Grp G] {V : Type v}

structure Act (G : Type u) [Grp G] (V : Type v) where
  go : G → V → V
  id : ∀ x, go 1 x = x
  mul : ∀ a b x, go (a*b) x = go a (go b x)
namespace Act
variable (T : Act G V)
@[simp] theorem undo (a : G) (x : V) : T.go a⁻ (T.go a x) = x := by rw [← T.mul,inv_mul,T.id]
@[simp] theorem redo (a : G) (x : V) : T.go a (T.go a⁻ x) = x := by rw [← T.mul,mul_inv,T.id]
theorem inj (a : G) (x y : V) (e : T.go a x = T.go a y) : x = y := by
  simpa using congrArg (T.go a⁻) e
def sets : Act G (Cut V) where
  go g A x := A (T.go g⁻ x)
  id A := by funext x; simp [T.id]
  mul a b A := by funext x; simp [T.mul]
def pairs : Act G (V × V) where
  go g e := (T.go g e.1,T.go g e.2)
  id e := by simp [T.id]
  mul a b e := by simp [T.mul]
@[simp] theorem eval (a : G) (A : Cut V) (x : V) :
    T.sets.go a A (T.go a x) = A x := by change A (T.go a⁻ (T.go a x)) = _; simp
@[simp] theorem co (a : G) (A : Cut V) : T.sets.go a (compl A) = compl (T.sets.go a A) := rfl
def stab (x : V) : Sub G where
  holds g := T.go g x = x
  id := T.id x
  prod {a b} ha hb := by rw [T.mul,hb,ha]
  rev {a} ha := by simpa only [ha] using T.undo a x
theorem mem {a : G} {x : V} : a ∈ T.stab x ↔ T.go a x = x := Iff.rfl
theorem stab_go (x : V) (a : G) : T.stab (T.go a x) = conj a (T.stab x) := by
  apply sub_ext; intro b
  change T.go b (T.go a x) = T.go a x ↔ T.go (a⁻ * b * a) x = x
  rw [T.mul,T.mul]
  exact ⟨fun e => by rw [e,T.undo],fun e => by simpa using congrArg (T.go a) e⟩
theorem pre {P : Sub G} {x : V} (h : FiniteSet (fun y => ∃ g, g ∈ P ∧ T.go g x = y)) :
    Pre P (T.stab x) := by
  letI : Nonempty {g // g ∈ P} := ⟨⟨1,P.id⟩⟩
  obtain ⟨l,hl⟩ := h
  obtain ⟨m,hm⟩ := finite_reps (fun a : {g // g ∈ P} => T.go a.val x) l
    (fun a => hl _ ⟨_,a.property,rfl⟩)
  refine ⟨m.map Subtype.val,?_⟩
  intro g hg
  obtain ⟨a,ha,e⟩ := hm ⟨g,hg⟩
  refine ⟨_,List.mem_map.mpr ⟨_,ha,rfl⟩,a.property,?_⟩
  change T.go (a.val⁻*g) x = x
  change T.go a.val x = T.go g x at e
  rw [T.mul,← e,T.undo]

theorem cross_go (a : G) (A B : Cut V) :
    crosses (T.sets.go a A) (T.sets.go a B) ↔ crosses A B := by
  rw [four,four]
  constructor
  · intro h i j
    obtain ⟨x,l,r⟩ := h i j
    exact ⟨T.go a⁻ x,l,r⟩
  · intro h i j
    obtain ⟨x,l,r⟩ := h i j
    exact ⟨T.go a x,by simp [l,r]⟩
end Act

structure Symmetry (G : Type u) [Grp G] (V : Type v) extends Act G V where
  adj : Graph V
  conn : Conn adj
  auto : ∀ a x y, adj (go a x) (go a y) ↔ adj x y
namespace Symmetry
variable (T : Symmetry G V)
theorem bound_go (a : G) (A : Cut V) (e : Edge V) :
    bd T.adj (T.sets.go a A) (T.pairs.go a e) ↔ bd T.adj A e := by
  change (T.adj (T.go a e.1) (T.go a e.2) ∧ T.sets.go a A (T.go a e.1) ≠
    T.sets.go a A (T.go a e.2)) ↔ _
  rw [T.auto,T.toAct.eval,T.toAct.eval]; rfl

end Symmetry
end Kropholler
