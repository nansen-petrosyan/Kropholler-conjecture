import Kropholler.Optimal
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

variable {T} {J : Ideal V} {n : Nat} {A : Cut V}
def Invariant (T : Symmetry G V) (J : Ideal V) :=
  ∀ a A, J.small A → J.small (T.sets.go a A)
theorem good_move (inv : T.Invariant J) (h : Good T.adj J n A) (a : G) :
    Good T.adj J n (T.sets.go a A) := by
  have aux : ∀ D, Big J D → Big J (T.sets.go a D) :=
    fun D b s => b (by simpa using inv a⁻ _ s)
  have k : ∀ e, bd T.adj (T.sets.go a A) e → bd T.adj A (T.pairs.go a⁻ e) :=
    fun e he => (T.bound_go a A _).mp (by simpa using he)
  have f := fin_inj h.2.1 _ k (fun x y _ _ => T.pairs.inj a⁻ x y)
  exact ⟨⟨aux _ h.1.1,aux _ h.1.2⟩,f,(Nat.le_antisymm (card_inj h.2.1 _ k (T.pairs.inj _))
    (card_inj f _ (fun e => (T.bound_go a A e).mpr) (T.pairs.inj _))).trans h.2.2⟩

theorem best_move (inv : T.Invariant J) (h : Best T.adj J A) (a : G) :
    Best T.adj J (T.sets.go a A) := by
  obtain ⟨⟨n,lo,ga,opt⟩⟩ := h
  refine ⟨n,lo,good_move inv ga a,?_⟩
  intro D hd
  apply Nat.le_trans _ (opt D hd)
  apply card_inj (finiteRivals T.conn lo ga) (T.sets.go a⁻) _ (T.sets.inj _)
  intro B hb
  exact ⟨good_move inv hb.1 _,(T.cross_go a _ _).mp (by simpa using hb.2)⟩
end Symmetry
end Kropholler
