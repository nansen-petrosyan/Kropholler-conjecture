import Kropholler.Tree
namespace Kropholler
open Grp Orientation Cuts Walls
local postfix:max "⁻" => Grp.inverse
variable {G : Type u} [Grp G] {V : Type v} {P Q H : Sub G}

namespace OneEdge
variable {T : Act G V} {x y : V} (h : OneEdge T x y H)
variable {M : Type w} [Grp M]
include h

theorem sep (a : G) :
    ∃ C : Cut V, C (T.go a x) ∧ ¬ C (T.go a y) ∧
    ∀ b, C (T.go b x) ≠ C (T.go b y) → T.go b x = T.go a x ∧ T.go b y = T.go a y := by
  obtain ⟨C,p,q,k⟩ := (h.move a).bridge
  exact ⟨C,p,q,fun b d => by
    simpa only [Act.mul,Act.undo] using k (b*a⁻) (by simpa only [Act.mul,Act.undo] using d)⟩

/-- Arbitrary increments on directed edges have a potential.
First solve any finite list by modifying one side of a bridge. -/
theorem finitePotential (f : G → M)
    (coh : ∀ a b, T.go a x = T.go b x → T.go a y = T.go b y → f a = f b)
    (l : List G) : ∃ p : V → M, ∀ a ∈ l, p (T.go a y) = p (T.go a x) * f a := by
  classical
  induction l with
  | nil => exact ⟨fun _ => 1,by simp⟩
  | cons a l ih =>
    obtain ⟨p,k⟩ := ih
    obtain ⟨C,u,v,s⟩ := h.sep a
    let m := p (T.go a x) * f a * (p (T.go a y))⁻
    let q := fun z => if C z then p z else m * p z
    have r : q (T.go a y) = q (T.go a x) * f a := by simp [q,u,v,m]
    refine ⟨q,?_⟩
    intro b hb
    rcases List.mem_cons.mp hb with rfl|t
    · exact r
    by_cases d : C (T.go b x) = C (T.go b y)
    · simp only [q,d,k b t]; split <;> simp [assoc]
    obtain ⟨e,j⟩ := s b d
    rw [coh b a e j,e,j]; exact r

def solves (T : Act G V) (x y : V) (f : G → M) (l : List G) (p : V → M) :=
  p x = 1 ∧ ∀ a ∈ l, p (T.go a y) = p (T.go a x) * f a

theorem integrate (f : G → M)
    (coh : ∀ a b, T.go a x = T.go b x → T.go a y = T.go b y → f a = f b) :
    ∃ p : V → M, p x = 1 ∧ ∀ a, p (T.go a y) = p (T.go a x) * f a := by
  have ex : ∀ l, ∃ p, solves T x y f l p := by
    intro l
    obtain ⟨p,k⟩ := h.finitePotential f coh l
    exact ⟨fun z => (p x)⁻ * p z,inv_mul _,fun a t => by dsimp; rw [k a t,assoc]⟩
  let determined := fun v => ∃ l, ∀ p q, solves T x y f l p → solves T x y f l q → p v = q v
  have root : determined x := ⟨[],fun _ _ a b => a.1.trans b.1.symm⟩
  have step : ∀ a, determined (T.go a x) = determined (T.go a y) := by
    intro a
    have strip : ∀ l p, solves T x y f (a::l) p → solves T x y f l p :=
      fun l p k => ⟨k.1,fun g t => k.2 g (List.mem_cons_of_mem _ t)⟩
    apply propext
    constructor
    · rintro ⟨l,k⟩
      refine ⟨a::l,fun p q u v => ?_⟩
      rw [u.2 a (by simp),v.2 a (by simp),k p q (strip _ _ u) (strip _ _ v)]
    · rintro ⟨l,k⟩
      refine ⟨a::l,fun p q u v => ?_⟩
      have z := k p q (strip _ _ u) (strip _ _ v)
      rw [u.2 a (by simp),v.2 a (by simp)] at z
      simpa using congrArg (fun t => t * (f a)⁻) z
  have all : ∀ v, determined v := fun v => Eq.mp (h.connected _ step x v) root
  let l := fun v => (all v).choose
  let p := fun v => (ex (l v)).choose v
  refine ⟨p,(ex (l x)).choose_spec.1,?_⟩
  intro a
  let L := a :: (l (T.go a x) ++ l (T.go a y))
  obtain ⟨q,k⟩ := ex L
  have same : ∀ v, (∀ g ∈ l v, g ∈ L) → p v = q v :=
    fun v sub => (all v).choose_spec (ex (l v)).choose q (ex (l v)).choose_spec
      ⟨k.1,fun g t => k.2 _ (sub _ t)⟩
  rw [same (T.go a x) (by simp [L]; grind),same (T.go a y) (by simp [L]; grind)]
  exact k.2 a (by simp [L])
end OneEdge
end Kropholler
