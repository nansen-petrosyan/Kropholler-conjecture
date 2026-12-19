import Kropholler.Neumann

namespace Kropholler

class Grp (G : Type u) extends Mul G, OfNat G 1 where
  inverse : G → G
  assoc : ∀ a b c : G, a * b * c = a * (b * c)
  unit : ∀ a : G, (1 : G) * a = a
  inv_mul : ∀ a : G, inverse a * a = 1

variable {G : Type u} [Grp G]
open Grp
local postfix:max "⁻" => Grp.inverse

attribute [simp] Grp.unit Grp.inv_mul

theorem cancelL (a : G) {x y : G} (h : a*x = a*y) : x = y := by
  have hh := congrArg (fun z => a⁻ * z) h
  simpa [← assoc] using hh

@[simp] theorem mul_inv (a : G) : a * a⁻ = 1 := by
  have e : a⁻ ⁻ * 1 = a := by rw [← inv_mul a, ← assoc, inv_mul, unit]
  calc
    a * a⁻ = (a⁻ ⁻ * 1) * a⁻ := by rw [e]
    _ = 1 := by rw [assoc, unit, inv_mul]

@[simp] theorem right_unit (a : G) : a * 1 = a := by
  calc
    a * 1 = a * (a⁻ * a) := by rw [inv_mul]
    _ = a := by rw [← assoc, mul_inv, unit]

@[simp] theorem inv_inv (a : G) : a⁻ ⁻ = a := by
  apply cancelL a⁻
  simp

@[simp] theorem undo (a b : G) : a⁻ * (a*b) = b := by rw [← assoc, inv_mul, unit]
@[simp] theorem redo (a b : G) : a * (a⁻*b) = b := by rw [← assoc, mul_inv, unit]
@[simp] theorem undoR (a b : G) : a*b*b⁻ = a := by rw [assoc,mul_inv,right_unit]
@[simp] theorem redoR (a b : G) : a*b⁻*b = a := by rw [assoc,inv_mul,right_unit]

@[simp] theorem inv_product (a b : G) : (a*b)⁻ = b⁻ * a⁻ := by
  apply cancelL (a*b)
  rw [mul_inv,assoc,redo,mul_inv]

structure Sub (G : Type u) [Grp G] where
  holds : G → Prop
  id : holds 1
  prod : ∀ {a b}, holds a → holds b → holds (a*b)
  rev : ∀ {a}, holds a → holds (a⁻)

instance : Membership G (Sub G) := ⟨Sub.holds⟩

def meet (P Q : Sub G) : Sub G where
  holds x := x ∈ P ∧ x ∈ Q
  id := ⟨P.id,Q.id⟩
  prod a b := ⟨P.prod a.1 b.1,Q.prod a.2 b.2⟩
  rev a := ⟨P.rev a.1,Q.rev a.2⟩

def conj (g : G) (P : Sub G) : Sub G where
  holds x := g⁻ * x * g ∈ P
  id := by simpa using P.id
  prod {a b} ha hb := by
    have e : g⁻ * a * g * (g⁻ * b * g) = g⁻ * (a*b) * g := by
      simp [assoc]
    rw [← e]
    exact P.prod ha hb
  rev {a} ha := by simpa [assoc] using P.rev ha

def lc (P : Sub G) (g x : G) : Prop := g⁻ * x ∈ P
def rc (P : Sub G) (g x : G) : Prop := x * g⁻ ∈ P

def RelFin (P : Sub G) (A : G → Prop) : Prop :=
  ∃ fs : List G, ∀ x, A x → ∃ f ∈ fs, rc P f x

def Pre (P Q : Sub G) : Prop :=
  ∃ fs : List G, ∀ x, x ∈ P → ∃ f ∈ fs, f ∈ P ∧ lc Q f x

theorem lc_self (P : Sub G) (x : G) : lc P x x := by
  unfold lc
  rw [inv_mul]
  exact P.id

theorem lc_same {P : Sub G} {x y : G} (h : lc P x y) : lc P x = lc P y := by
  funext z
  apply propext
  unfold lc at *
  constructor
  · intro hz
    have e : y⁻ * x * (x⁻ * z) = y⁻ * z := by simp [assoc]
    rw [← e]
    exact P.prod (by simpa using P.rev h) hz
  · intro hz
    have e : x⁻ * y * (y⁻ * z) = x⁻ * z := by simp [assoc]
    rw [← e]
    exact P.prod h hz

def leftMoves (K : Sub G) : Moves {x // x ∈ K} (G → Prop) where
  act g A x := A (g.val⁻ * x)
  one := ⟨1,K.id⟩
  mul a b := ⟨a.val*b.val,K.prod a.property b.property⟩
  inv a := ⟨a.val⁻,K.rev a.property⟩
  unit A := by
    have h : (1:G)⁻ = 1 := by simpa using inv_mul (1:G)
    funext x
    simp [h]
  comp a b A := by funext x; simp [assoc]
  undo a A := by funext x; simp

theorem move_coset (K P : Sub G) (g : {x // x ∈ K}) :
    (leftMoves K).act g P.holds = lc P g.val := rfl

theorem escape_coset (K P : Sub G) (h : ¬ Pre K P) :
    (leftMoves K).Escapes P.holds := by
  classical
  intro ls
  apply Classical.byContradiction
  intro neg
  have pick : ∀ C : G → Prop, ∃ a : G, (∃ b, b ∈ K ∧ C = lc P b) →
      a ∈ K ∧ C = lc P a := by
    intro C
    by_cases hh : ∃ b, b ∈ K ∧ C = lc P b
    · exact ⟨hh.choose,fun _ => hh.choose_spec⟩
    · exact ⟨1,fun he => (hh he).elim⟩
  let f := fun C => (pick C).choose
  apply h
  refine ⟨ls.map f,?_⟩
  intro x hx
  have hx' : lc P x ∈ ls := Classical.byContradiction (fun hn => neg ⟨⟨x,hx⟩,hn⟩)
  obtain ⟨ha,eq⟩ := (pick (lc P x)).choose_spec ⟨x,hx,rfl⟩
  exact ⟨_,List.mem_map.mpr ⟨_,hx',rfl⟩,ha,eq ▸ lc_self P x⟩

end Kropholler
