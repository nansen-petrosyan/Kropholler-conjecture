import Kropholler.Cover
namespace Kropholler
open Grp
variable {G : Type u} [Grp G]
local postfix:max "⁻" => Grp.inverse

def delta (s : G) (B : G → Prop) (x : G) : Prop := ¬ (B x ↔ B (x*s))
def rightInv (H : Sub G) (A : G → Prop) : Prop :=
  ∀ x h, h ∈ H → (A (x*h) ↔ A x)
def leftInv (H : Sub G) (A : G → Prop) : Prop :=
  ∀ h, h ∈ H → ∀ x, A (h*x) ↔ A x
def almost (H : Sub G) (A : G → Prop) : Prop := ∀ s, RelFin H (delta s A)
def proper (H : Sub G) (A : G → Prop) : Prop :=
  ¬ RelFin H A ∧ ¬ RelFin H (fun x => ¬ A x)
def tr (t : G) (A : G → Prop) (x : G) := A (t⁻ * x)
def inter {X : Type u} (A B : X → Prop) (x : X) := A x ∧ B x
def compl {X : Type u} (A : X → Prop) (x : X) := ¬ A x
def symmDiff {X : Type u} (A B : X → Prop) (x : X) := ¬ (A x ↔ B x)
def union {X : Type u} (A B : X → Prop) (x : X) := A x ∨ B x

inductive Algebra (A : G → Prop) : (G → Prop) → Prop where
  | gen (t : G) : Algebra A (tr t A)
  | neg {B} : Algebra A B → Algebra A (compl B)
  | cap {B C} : Algebra A B → Algebra A C → Algebra A (inter B C)

theorem Algebra.right {H : Sub G} {A B : G → Prop} (h : Algebra A B)
    (r : rightInv H A) : rightInv H B := by
  induction h with
  | gen t => intro x g hg; simp [tr,← assoc,r _ _ hg]
  | neg _ ih => intro x g hg; simp [compl,ih _ _ hg]
  | cap _ _ ih ik => intro x g hg; simp [inter,ih _ _ hg,ik _ _ hg]

/-- A finite symmetric difference, encoded inductively. -/
inductive Span (ks : List (Sub G)) : (G → Prop) → Prop where
  | zero : Span ks (fun _ => False)
  | cos (P : Sub G) (g : G) : P ∈ ks → Span ks (lc P g)
  | add {A B} : Span ks A → Span ks B → Span ks (symmDiff A B)

def Closed (ks : List (Sub G)) := ∀ P ∈ ks, ∀ Q ∈ ks, meet P Q ∈ ks

theorem Span.ext {ks : List (Sub G)} {A B : G → Prop} (h : Span ks A)
    (e : ∀ x, B x ↔ A x) : Span ks B := by
  rw [show B = A from funext fun x => propext (e x)]
  exact h

theorem Span.cap {ks : List (Sub G)} (cl : Closed ks) {A B : G → Prop}
    (h : Span ks A) (k : Span ks B) : Span ks (inter A B) := by
  classical
  induction h with
  | zero => apply Span.zero.ext; intro x; simp [inter]
  | add ha hb ia ib =>
    apply (Span.add ia ib).ext
    intro x
    unfold inter symmDiff
    grind
  | cos P g hp =>
    induction k with
    | zero => apply Span.zero.ext; intro x; simp [inter]
    | add ha hb ia ib =>
      apply (Span.add ia ib).ext
      intro x
      unfold inter symmDiff
      grind
    | cos Q f hq =>
      by_cases ex : ∃ x, lc P g x ∧ lc Q f x
      · obtain ⟨x,hx,hy⟩ := ex
        rw [lc_same hx,lc_same hy]
        exact Span.cos _ x (cl P hp Q hq)
      · have eq : inter (lc P g) (lc Q f) = fun _ => False := by
          funext x; exact propext ⟨fun hx => ex ⟨x,hx⟩,False.elim⟩
        rw [eq]
        exact Span.zero

theorem Span.cup {ks : List (Sub G)} (cl : Closed ks) {A B : G → Prop}
    (h : Span ks A) (k : Span ks B) : Span ks (union A B) := by
  have e : union A B = symmDiff (symmDiff A B) (inter A B) := by
    funext x; apply propext; unfold union symmDiff inter; grind
  rw [e]
  exact (h.add k).add (h.cap cl k)

theorem Span.diff {A B : G → Prop} {ks : List (Sub G)} (cl : Closed ks)
    (h : Span ks A) (k : Span ks B) : Span ks (inter A (compl B)) := by
  have e : inter A (compl B) = symmDiff A (inter A B) := by
    funext x; apply propext; unfold compl symmDiff inter; grind
  rw [e]
  exact h.add (h.cap cl k)

theorem Span.localize {ks : List (Sub G)} (cl : Closed ks)
    {I : Type v} (l : List I) (C : I → G → Prop) (B : G → Prop)
    (cov : ∀ x, B x → ∃ i ∈ l, C i x)
    (pieces : ∀ i ∈ l, Span ks (inter (C i) B)) : Span ks B := by
  let R := fun (s : List I) x => ∃ i ∈ s, inter (C i) B x
  have aux : ∀ s : List I, (∀ i ∈ s, Span ks (inter (C i) B)) → Span ks (R s) := by
    intro s
    induction s with
    | nil => simpa [R] using (fun _ : ∀ i ∈ ([] : List I), Span ks (inter (C i) B) => Span.zero (ks := ks))
    | cons i s ih =>
      intro hs
      have e : R (i::s) = union (inter (C i) B) (R s) := by
        funext x; simp [R,union,or_and_right,exists_or]
      rw [e]
      exact (hs i (by simp)).cup cl (ih (fun j hj => hs j (by simp [hj])))
  have e : B = R l := by
    funext x
    apply propext
    constructor
    · intro hx; obtain ⟨i,hi,hit⟩ := cov x hx; exact ⟨i,hi,hit,hx⟩
    · rintro ⟨_,_,_,hx⟩; exact hx
  exact e.symm ▸ aux l pieces
end Kropholler
