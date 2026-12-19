import Kropholler.Generation
namespace Kropholler
open Grp Orientation Cuts Walls
local postfix:max "⁻" => Grp.inverse
variable {G : Type u} [Grp G] {V : Type v} {P Q H : Sub G}

variable {M : Type w} [Grp M]
/-- A homomorphism on a subgroup. Values off that subgroup are ignored. -/
def OnSub (P : Sub G) (f : G → M) :=
  f 1 = 1 ∧ ∀ a b, a ∈ P → b ∈ P → f (a*b) = f a * f b
def HomLaw (F : G → M) := F 1 = 1 ∧ ∀ a b, F (a*b) = F a * F b
def ExtendsOn (F : G → M) (P : Sub G) (f : G → M) :=
  ∀ a, a ∈ P → F a = f a
def UniqueHom (p : (G → M) → Prop) :=
  ∃ F, HomLaw F ∧ p F ∧ ∀ L, HomLaw L → p L → L = F
namespace OneEdge
variable {T : Act G V} {x y : V} (h : OneEdge T x y H)

theorem frame {f : G → M} (hf : OnSub (T.stab x) f) :
    ∃ L : G → M, L 1 = 1 ∧ ∀ g k, k ∈ T.stab x → L (g*k) = L g * f k := by
  classical
  have ex : ∀ v, ∃ a, (∃ b, T.go b x = v) → T.go a x = v := by
    intro v
    by_cases p : ∃ b, T.go b x = v
    · exact ⟨p.choose,fun _ => p.choose_spec⟩
    exact ⟨1,fun k => (p k).elim⟩
  let rep := fun v => (ex v).choose
  let A := fun g => f ((rep (T.go g x))⁻*g)
  have r : ∀ g k, k ∈ T.stab x → A (g*k) = A g * f k := by
    intro g k hk
    have m : (rep (T.go g x))⁻*g ∈ T.stab x := diffMem ((ex _).choose_spec ⟨g,rfl⟩)
    simp only [A,T.mul,T.mem.mp hk,← assoc,hf.2 _ _ m hk]
  exact ⟨fun g => (A 1)⁻ * A g,inv_mul _,fun g k p => by dsimp; rw [r g k p,assoc]⟩

include h
theorem glue (L R : G → M) (l : L 1 = 1)
    (coh : ∀ a k, k ∈ T.pairs.stab (x,y) → L (a*k) * (R (a*k))⁻ = L a * (R a)⁻) :
    ∃ (F : G → M) (p : V → M), F 1 = 1 ∧
      (∀ g, F g = p (T.go g x) * L g) ∧ ∀ g, F g = p (T.go g y) * R g := by
  have k : ∀ a b, T.go a x = T.go b x → T.go a y = T.go b y →
      L a * (R a)⁻ = L b * (R b)⁻ := by
    intro a b e j
    have eq : T.pairs.go a (x,y) = T.pairs.go b (x,y) := Prod.ext e j
    simpa using (coh a _ (diffMem eq)).symm
  obtain ⟨p,z,u⟩ := h.integrate _ k
  refine ⟨fun g => p (T.go g x) * L g,p,by simp [T.id,z,l],fun _ => rfl,?_⟩
  intro g
  rw [u g]; simp [assoc]

omit h in
theorem both {k : G} : k ∈ T.pairs.stab (x,y) ↔ k ∈ T.stab x ∧ k ∈ T.stab y :=
  Prod.mk.injEq _ _ _ _ |>.to_iff

omit h in
theorem lawRight {L F f : G → M} {p : V → M}
    (l : ∀ g k, k ∈ T.stab x → L (g*k) = L g * f k)
    (z : ∀ g, F g = p (T.go g x) * L g) :
    ∀ g k, k ∈ T.stab x → F (g*k) = F g * f k := by
  intro g k hk
  rw [z (g*k),T.mul,T.mem.mp hk,l g k hk,← assoc,← z]

omit h in
theorem agrees {F f : G → M} (i : F 1 = 1)
    (l : ∀ g k, k ∈ P → F (g*k) = F g * f k) : ExtendsOn F P f :=
  fun k p => by simpa [i] using l 1 k p
end OneEdge
end Kropholler
