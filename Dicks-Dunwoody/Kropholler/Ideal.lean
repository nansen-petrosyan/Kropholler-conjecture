import Kropholler.Cuts
namespace Kropholler.Cuts
open Orientation
variable {V : Type u} {A B C : Cut V} {R : Graph V} {n : Nat}

structure Ideal (V : Type u) where
  small : Cut V → Prop
  none : small (fun _ => False)
  down : ∀ {A B}, small A → (∀ x, B x → A x) → small B
  add : ∀ {A B}, small A → small B → small (union A B)
variable {J : Ideal V}
def Big (J : Ideal V) (A : Cut V) := ¬ J.small A
def Deep (J : Ideal V) (A : Cut V) := Big J A ∧ Big J (compl A)
theorem Big.up (h : Big J A) (sub : ∀ x, A x → B x) : Big J B :=
  fun u => h (J.down u sub)
theorem Big.ex (h : Big J A) : ∃ x, A x := by
  exact Classical.byContradiction fun bad => h (J.down J.none (fun x hx => bad ⟨x,hx⟩))
end Kropholler.Cuts
