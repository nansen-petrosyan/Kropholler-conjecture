import Kropholler.DD
namespace Kropholler.V19
open Grp Orientation Cuts Walls Seed
local postfix:max "⁻" => Grp.inverse
variable {G : Type u} [Grp G] {V : Type v} {P H : Sub G}

variable {T : Act G V} {D : Cut V}
def orb (T : Act G V) (D : Cut V) (E : Cut V) := ∃ a, T.sets.go a D = E
def diff (T : Act G V) (D : Cut V) (x y : V) (E : Cut V) := orb T D E ∧ E x ≠ E y
def finiteSep (T : Act G V) (D : Cut V) := ∀ x y, FiniteSet (diff T D x y)
noncomputable def dist (T : Act G V) (D : Cut V) (x y : V) := cardS (diff T D x y)
theorem move_orb {E : Cut V} (k : orb T D E) (a : G) : orb T D (T.sets.go a E) := by
  obtain ⟨g,rfl⟩ := k
  exact ⟨a*g,T.sets.mul _ _ _⟩
theorem move_diff {x y : V} {E : Cut V} (k : diff T D x y E) (a : G) :
    diff T D (T.go a x) (T.go a y) (T.sets.go a E) :=
  ⟨move_orb k.1 _,by simpa using k.2⟩
variable (f : finiteSep T D)
include f
theorem iso (a : G) (x y : V) : dist T D (T.go a x) (T.go a y) = dist T D x y := by
  have le : ∀ a x y, dist T D x y ≤ dist T D (T.go a x) (T.go a y) :=
    fun a x y => card_inj (f _ _) _ (fun _ p => move_diff p a) (T.sets.inj a)
  exact Nat.le_antisymm (by simpa using le a⁻ (T.go a x) (T.go a y)) (le _ _ _)
theorem tri (x y z : V) : dist T D x z ≤ dist T D x y + dist T D y z := by
  have u := union_card (f x y) (f y z)
  apply Nat.le_trans _ (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq u))
  apply card_mono (fin_add (f x y) (f y z))
  rintro E ⟨k,h⟩
  by_cases e : E x = E y
  · exact .inr ⟨k,e ▸ h⟩
  exact .inl ⟨k,e⟩
omit f in
theorem symmetry (T : Act G V) (D : Cut V) (x y : V) : dist T D x y = dist T D y x := by
  unfold dist; congr 1; funext E; simp only [diff,ne_comm]

/-- If the orbit is bounded, all translates outside a finite exception
list agree at the origin. -/
theorem boundedAgreement (v : V) (b : Nat) (h : ∀ g, dist T D v (T.go g v) ≤ b) :
    ∃ S : Cut (Cut V), FiniteSet S ∧ ∀ a c, ¬ S (T.sets.go a D) → ¬ S (T.sets.go c D) →
      T.sets.go a D v = T.sets.go c D v := by
  let part := fun (S : Cut (Cut V)) g E => diff T D v (T.go g v) E ∧ ¬ S E
  have pf : ∀ S g, FiniteSet (part S g) := fun S g => fin_sub (f _ _) (fun _ k => k.1)
  let p := fun n => ∃ S, FiniteSet S ∧ ∀ g, cardS (part S g) ≤ n
  obtain ⟨n,⟨S,s,k⟩,lo⟩ := least (p := p)
    ⟨b,fun _ => False,⟨[],fun _ e => e.elim⟩,fun g =>
      Nat.le_trans (card_mono (f _ _) (fun _ t => t.1)) (h g)⟩
  have claim : ∀ g E, orb T D E → ¬ S E → ¬ S (T.sets.go g⁻ E) → E v = E (T.go g v) := by
    intro g E u ne me
    apply Classical.byContradiction; intro bad
    have pos : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _)
      (Nat.lt_of_lt_of_le (card_lt (p := fun _ => False) (pf S g)
        (fun _ t => t.elim) (x := E) ⟨⟨u,bad⟩,ne⟩ id) (k g))
    have sf := fin_add s (fin_add (f v (T.go g v)) (f v (T.go g⁻ v)))
    let L := fun B => S B ∨ diff T D v (T.go g v) B ∨ diff T D v (T.go g⁻ v) B
    let R := fun B => S B ∨ L (T.sets.go g B)
    have rf : FiniteSet R := fin_add s (fin_inj sf (T.sets.go g) (fun _ t => t) (fun _ _ _ _ => T.sets.inj g _ _))
    have low : n ≤ n-1 := by
      apply lo; refine ⟨R,rf,?_⟩
      intro a
      let U := fun B => part S (g*a) B ∧ ¬ diff T D v (T.go g v) B
      have uk : ∀ B, U B → part S (g*a) B := fun _ j => j.1
      have le : cardS (part R a) ≤ cardS U := by
        apply card_inj (fin_sub (pf S (g*a)) uk) (T.sets.go g) _ (T.sets.inj g)
        rintro B ⟨j,t⟩
        have t := fun h => t (Or.inr h)
        have m := move_diff j g
        have i : ¬ S (T.sets.go g B) := fun z => t (.inl z)
        have r : ¬ diff T D v (T.go g v) (T.sets.go g B) := fun z => t (.inr (.inl z))
        refine ⟨⟨⟨m.1,?_⟩,i⟩,r⟩
        rw [Act.mul]
        have eq : T.sets.go g B v = T.sets.go g B (T.go g v) :=
          Classical.byContradiction fun e => r ⟨m.1,e⟩
        rw [eq]; exact m.2
      have z := k (g*a)
      by_cases t : E v ≠ E (T.go (g*a) v)
      · have lt := card_lt (pf S (g*a)) uk (x := E) ⟨⟨u,t⟩,ne⟩ (fun t => t.2 ⟨u,bad⟩)
        omega
      have extra : part S a (T.sets.go g⁻ E) := by
        refine ⟨⟨move_orb u _,?_⟩,me⟩
        change E (T.go g⁻ ⁻ v) ≠ E (T.go g⁻ ⁻ (T.go a v))
        rw [inv_inv,← T.mul]; grind
      have lt := card_lt (pf S a) (p := part R a)
        (fun B j => ⟨j.1,fun m => j.2 (.inl m)⟩) extra
        (fun j => j.2 (.inr (by simp only [R,Act.redo]; exact .inr (.inl ⟨u,bad⟩))))
      have ka := k a
      omega
    omega
  refine ⟨S,s,?_⟩
  intro a c j t
  have z := claim (a*c⁻) (T.sets.go a D) ⟨a,rfl⟩ j (by simpa [Act.mul] using t)
  rw [Act.mul,T.eval] at z
  exact z


omit f in
theorem smallPreimage {B : Cut G} (le : Pre (T.sets.stab D) P)
    (fin : FiniteSet (fun E => ∃ g, B g ∧ T.sets.go g⁻ D = E)) : RelFin P B := by
  obtain ⟨l,k⟩ := fin
  apply RelFin.virtual _ le
  apply RelFin.pieces l (fun E g => T.sets.go g⁻ D = E)
  · intro E _
    by_cases p : ∃ g, T.sets.go g⁻ D = E
    · obtain ⟨a,rfl⟩ := p
      refine ⟨[a],fun g t => ⟨a,by simp,?_⟩⟩
      change T.sets.go (g*a⁻) D = D
      rw [Act.mul,← t,Act.redo]
    exact ⟨[],fun g t => (p ⟨g,t⟩).elim⟩
  exact fun g t => ⟨_,k _ ⟨g,t,rfl⟩,rfl⟩

theorem unbounded (v : V) (le : Pre (T.sets.stab D) P)
    (pr : proper P (fun g => D (T.go g v))) (b : Nat) :
    ∃ g, b < dist T D v (T.go g v) := by
  apply Classical.byContradiction; intro bad
  obtain ⟨S,s,k⟩ := boundedAgreement f v b (fun g => Nat.le_of_not_lt fun z => bad ⟨g,z⟩)
  have e : ∀ g, T.sets.go g⁻ D v = D (T.go g v) := fun g => by
    change D (T.go g⁻ ⁻ v) = _; rw [inv_inv]
  by_cases p : ∃ g, ¬ S (T.sets.go g⁻ D) ∧ D (T.go g v)
  · obtain ⟨g,m,t⟩ := p
    apply pr.2; apply smallPreimage le; apply fin_sub s
    rintro _ ⟨a,u,rfl⟩
    apply Classical.byContradiction; intro j
    have z := k g⁻ a⁻ m j
    rw [e,e] at z
    exact u (Eq.mp z t)
  apply pr.1; apply smallPreimage le; apply fin_sub s
  rintro _ ⟨a,u,rfl⟩
  exact Classical.byContradiction fun j => p ⟨a,j,u⟩

def bounded (T : Act G V) (D : Cut V) (v : V) : Ideal V where
  small A := ∃ b, ∀ g, A (T.go g v) → dist T D v (T.go g v) ≤ b
  none := ⟨0,fun _ p => p.elim⟩
  down h sub := by
    obtain ⟨b,k⟩ := h
    exact ⟨b,fun g u => k g (sub _ u)⟩
  add h k := by
    obtain ⟨b,p⟩ := h
    obtain ⟨c,q⟩ := k
    refine ⟨b+c,?_⟩
    rintro g (t|t)
    · exact Nat.le_trans (p g t) (Nat.le_add_right _ _)
    · exact Nat.le_trans (q g t) (Nat.le_add_left _ _)

theorem deepOrbit (v : V) (le : Pre (T.sets.stab D) P)
    (pr : proper P (fun g => D (T.go g v))) : Deep (bounded T D v) D := by
  have aux : ∀ i : Prop, (∃ b, ∀ g, D (T.go g v) = i → dist T D v (T.go g v) ≤ b) → False := by
    rintro i ⟨b,h⟩
    obtain ⟨a,ha⟩ := unbounded f v le pr (b+b)
    let L := fun x E => orb T D E ∧ E x = i
    have s : FiniteSet (L v) := by
      apply fin_sub (f v (T.go a v))
      rintro _ ⟨⟨g,rfl⟩,p⟩
      refine ⟨⟨g,rfl⟩,?_⟩
      intro j
      have q := h g⁻ p
      have t := h (g⁻*a) (by rw [T.mul]; exact j.symm.trans p)
      have z := tri f (T.go g⁻ v) v (T.go (g⁻*a) v)
      rw [symmetry _ _ (T.go g⁻ v) v,T.mul,iso f] at z
      rw [T.mul] at t
      omega
    have all : ∀ g, FiniteSet (L (T.go g v)) ∧ cardS (L (T.go g v)) ≤ cardS (L v) := by
      intro g
      have k : ∀ E, L (T.go g v) E → L v (T.sets.go g⁻ E) :=
        fun E u => ⟨move_orb u.1 _,by change E (T.go g⁻ ⁻ v) = i; rw [inv_inv]; exact u.2⟩
      exact ⟨fin_inj s _ k (fun _ _ _ _ => T.sets.inj _ _ _),card_inj s _ k (T.sets.inj _)⟩
    obtain ⟨g,hg⟩ := unbounded f v le pr (cardS (L v)+cardS (L v))
    obtain ⟨j,k⟩ := all g
    have z := union_card s j
    have w : dist T D v (T.go g v) ≤ cardS (fun E => L v E ∨ L (T.go g v) E) := by
      apply card_mono (fin_add s j)
      rintro E ⟨u,t⟩
      by_cases m : E v = i
      · exact .inl ⟨u,m⟩
      exact .inr ⟨u,by grind⟩
    omega
  constructor
  · rintro ⟨b,h⟩
    exact aux True ⟨b,fun g k => h g (of_eq_true k)⟩
  · rintro ⟨b,h⟩
    exact aux False ⟨b,fun g k => h g (of_eq_false k)⟩


omit f in
theorem finiteMax {I : Type v} (l : List I) (m : I → Nat) : ∃ b, ∀ i ∈ l, m i ≤ b := by
  induction l with
  | nil => exact ⟨0,by simp⟩
  | cons i l ih =>
    obtain ⟨b,k⟩ := ih
    refine ⟨m i+b,?_⟩
    intro j t
    rcases List.mem_cons.mp t with rfl|t
    · omega
    · have := k j t; omega

theorem smallBound (v : V) (z : V) (ht : FiniteSet (fun w => ∃ p, p ∈ P ∧ T.go p z = w))
    (A : Cut V) (k : (dustIdeal P (fun g => T.go g v)).small A) : (bounded T D v).small A := by
  obtain ⟨l,h⟩ := k
  obtain ⟨s,u⟩ := ht
  obtain ⟨b,t⟩ := finiteMax s (dist T D z)
  obtain ⟨c,j⟩ := finiteMax l (fun e => dist T D v (T.go e.1 z) + dist T D z (T.go e.2⁻ v))
  refine ⟨b+c,?_⟩
  intro g hg
  obtain ⟨⟨a,r⟩,m,p⟩ := h g hg
  let y := a⁻ * g * r
  have pt := t _ (u _ ⟨y,p,rfl⟩)
  have lim : dist T D v (T.go a z) + dist T D z (T.go r⁻ v) ≤ c := j _ m
  have i := tri f v (T.go a z) (T.go g v)
  have q := tri f z (T.go y z) (T.go y (T.go r⁻ v))
  rw [iso f] at q
  have eq : T.go g v = T.go a (T.go y (T.go r⁻ v)) := by simp [y,T.mul]
  have e : dist T D (T.go a z) (T.go g v) = dist T D z (T.go y (T.go r⁻ v)) := by
    rw [eq,iso f]
  omega

end Kropholler.V19
