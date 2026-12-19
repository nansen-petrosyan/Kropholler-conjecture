import Std

namespace Kropholler

variable {A : Type u}

/-- A finite upper bound on the sizes of all finite samples. -/
def Bound (p : A → Prop) (n : Nat) : Prop :=
  ∀ l : List A, l.Nodup → (∀ a ∈ l, p a) → l.length ≤ n

theorem sample_le (l r : List A) (nd : l.Nodup) (sub : ∀ a ∈ l, a ∈ r) :
    l.length ≤ r.length := by
  induction l generalizing r with
  | nil => simp
  | cons a l ih =>
    obtain ⟨s,t,eq⟩ := List.mem_iff_append.mp (sub a (by simp))
    subst r
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    have h := ih (s ++ t) tail (by
      intro b hb
      have ne : b ≠ a := by intro e; subst b; exact fresh hb
      have h := sub b (by simp [hb])
      simpa [ne] using h)
    simp only [List.length_append, List.length_cons] at *
    omega

theorem bound_of_cover (p : A → Prop) (l : List A) (h : ∀ a, p a → a ∈ l) :
    Bound p l.length :=
  fun r nd sub => sample_le r l nd (fun a ha => h a (sub a ha))

theorem max_sample {p : A → Prop} {n : Nat} (h : Bound p n) :
    ∃ l : List A, l.Nodup ∧ ∀ a, a ∈ l ↔ p a := by
  classical
  suffices ∀ k : Nat, ∀ s : List A, n < s.length + k → s.Nodup → (∀ a ∈ s, p a) →
      ∃ l : List A, l.Nodup ∧ ∀ a, a ∈ l ↔ p a from
    this (n+1) [] (by simp) (by simp) (by simp)
  intro k
  induction k with
  | zero =>
    intro s hk nd hs
    have := h s nd hs
    omega
  | succ k ih =>
    intro s hk nd hs
    by_cases done : ∀ a, p a → a ∈ s
    · exact ⟨s,nd,fun a => ⟨hs a,done a⟩⟩
    · simp only [Classical.not_forall, not_imp] at done
      obtain ⟨a,ha,fresh⟩ := done
      apply ih (a :: s) (by simp only [List.length_cons]; omega)
        (List.nodup_cons.mpr ⟨fresh,nd⟩)
      intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact ha
      · exact hs b hb

theorem least {p : Nat → Prop} (h : ∃ n, p n) : ∃ n, p n ∧ ∀ m, p m → n ≤ m := by
  classical
  obtain ⟨n,hn⟩ := h
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases ok : ∀ m, p m → n ≤ m
    · exact ⟨n,hn,ok⟩
    simp only [Classical.not_forall, not_imp, Nat.not_le] at ok
    obtain ⟨m,hm,lt⟩ := ok
    exact ih m lt hm

theorem two_samples {p : A → Prop} {n : Nat} (h : Bound p n) (a b : List A)
    (ha : a.Nodup) (hb : b.Nodup) (pa : ∀ x ∈ a, p x)
    (pb : ∀ x ∈ b, p x) (disj : ∀ x ∈ a, x ∉ b) :
    a.length + b.length ≤ n := by
  rw [← List.length_append]
  apply h
  · exact List.pairwise_append.mpr ⟨ha,hb,fun x hx y hy eq => disj x hx (eq.symm ▸ hy)⟩
  · intro x hx
    exact (List.mem_append.mp hx).elim (pa x) (pb x)

end Kropholler
