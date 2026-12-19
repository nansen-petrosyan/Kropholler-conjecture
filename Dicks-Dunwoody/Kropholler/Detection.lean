import Kropholler.Uniform
namespace Kropholler
variable {G : Type u} [Grp G]

/-- A family of normalised subgroups, graded by height. -/
structure Basis (G : Type u) [Grp G] where
  types : List (Sub G)
  ht : Sub G → Nat
  strict : ∀ P ∈ types, ∀ Q ∈ types, Pre P Q → P = Q ∨ ht P < ht Q

structure Atom (b : Basis G) where
  P : Sub G
  ok : P ∈ b.types
  carrier : G → Prop
  coset : ∃ x, carrier = lc P x

variable {b : Basis G}
theorem Atom.ext {a d : Atom b} (e : a.P = d.P) (k : a.carrier = d.carrier) :
    a = d := by
  cases a; cases d; congr

noncomputable def Atom.rep (a : Atom b) : G := a.coset.choose
theorem Atom.eq_lc (a : Atom b) : a.carrier = lc a.P a.rep := a.coset.choose_spec
def Atom.height (a : Atom b) := b.ht a.P

/-- Simultaneously isolate an atom in a bounded-height family. -/
theorem isolate (a : Atom b) (l : List (Atom b))
    (maxi : ∀ d ∈ l, Pre a.P d.P → a.P = d.P) :
    ∃ z, a.carrier z ∧ ∀ d ∈ l, d.carrier z → d = a := by
  let f := fun d : Atom b => (d.rep,d.P)
  obtain ⟨z,hz,unique⟩ := detectPoint a.P a.rep (l.map f) (by
    intro c hc h
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc
    exact (maxi d hd h).symm)
  refine ⟨z,by rw [a.eq_lc]; exact hz,?_⟩
  intro d hd hit
  rw [d.eq_lc] at hit
  have eq : lc d.P d.rep = lc a.P a.rep := unique (f d) (List.mem_map.mpr ⟨d,hd,rfl⟩) hit
  have e : lc d.P z = lc a.P z := by rw [← lc_same hit,← lc_same hz,eq]
  apply Atom.ext
  · apply sub_ext
    intro x
    have he := congrFun e (z*x)
    simpa [lc] using (iff_of_eq he)
  · rw [d.eq_lc,a.eq_lc,eq]

open Classical in
noncomputable def hits (l : List (Atom b)) (z : G) :=
  l.filter fun d => decide (d.carrier z)

theorem hits_mem {l : List (Atom b)} {a : Atom b} {z : G} :
    a ∈ hits l z ↔ a ∈ l ∧ a.carrier z := by simp [hits]

theorem hits_nd {l : List (Atom b)} (nd : l.Nodup) (z : G) : (hits l z).Nodup :=
  List.Pairwise.filter _ nd

structure Expansion (b : Basis G) (F : G → Prop) where
  terms : List (Atom b)
  nd : terms.Nodup
  parity : ∀ z, F z ↔ (hits terms z).length % 2 = 1

theorem greatest {A : Type u} (h : A → Nat) (l : List A) (ne : l ≠ []) :
    ∃ a ∈ l, ∀ d ∈ l, h d ≤ h a := by
  induction l with
  | nil => contradiction
  | cons x l ih =>
    by_cases empty : l = []
    · subst l; exact ⟨x,by simp,by simp⟩
    obtain ⟨a,ha,m⟩ := ih empty
    by_cases le : h x ≤ h a
    · exact ⟨a,by simp [ha],fun d hd => (List.mem_cons.mp hd).elim
        (fun eq => eq.symm ▸ le) (m d)⟩
    · refine ⟨x,by simp,?_⟩
      intro d hd
      rcases List.mem_cons.mp hd with rfl | hd
      · exact Nat.le_refl _
      · exact Nat.le_trans (m d hd) (by omega)

theorem oneMore {A : Type u} (a : A) (s t : List A) (ds : s.Nodup) (dt : t.Nodup)
    (hs : a ∈ s) (ht : a ∉ t) (eq : ∀ d, d ≠ a → (d ∈ s ↔ d ∈ t)) :
    s.length = t.length + 1 := by
  have e : ∀ x, x ∈ s ↔ x ∈ a::t := by
    intro x
    by_cases h : x = a
    · subst x; simp [hs]
    · simp [h,eq x h]
  have h1 := sample_le s (a::t) ds (fun x => (e x).mp)
  have h2 := sample_le (a::t) s (List.nodup_cons.mpr ⟨ht,dt⟩) (fun x => (e x).mpr)
  exact Nat.le_antisymm h1 h2

variable {F : G → Prop}
/-- Uniqueness in Lemma 2.4, by isolating a highest atom of disagreement. -/
theorem Expansion.unique (r s : Expansion b F) (a : Atom b) :
    a ∈ r.terms ↔ a ∈ s.terms := by
  classical
  let bad := fun d => ¬ (d ∈ r.terms ↔ d ∈ s.terms)
  let l := (r.terms ++ s.terms).filter fun d => decide (bad d)
  have mem : ∀ d, d ∈ l ↔ bad d := by
    intro d; simp [l,bad]; grind
  apply Classical.byContradiction
  intro neg
  have ha := (mem a).mpr neg
  obtain ⟨p,hp,m⟩ := greatest Atom.height l (by intro e; rw [e] at ha; contradiction)
  obtain ⟨z,hz,only⟩ := isolate p l (by
    intro d hd h
    exact (b.strict _ p.ok _ d.ok h).resolve_right (Nat.not_lt_of_ge (m d hd)))
  have eq : ∀ d, d ≠ p → (d ∈ hits r.terms z ↔ d ∈ hits s.terms z) := by
    intro d ne
    rw [hits_mem,hits_mem]
    by_cases h : d.carrier z
    · have ok : d ∈ r.terms ↔ d ∈ s.terms :=
        Classical.byContradiction (fun hh => ne (only d ((mem d).mpr hh) h))
      rw [ok]
    · simp [h]
  have par := (r.parity z).symm.trans (s.parity z)
  have diff := (mem p).mp hp
  unfold bad at diff
  by_cases h : p ∈ r.terms
  · have hn : p ∉ s.terms := fun e => diff (iff_of_true h e)
    have := oneMore p _ _ (hits_nd r.nd z) (hits_nd s.nd z)
      (hits_mem.mpr ⟨h,hz⟩) (fun e => hn (hits_mem.mp e).1) eq
    omega
  · have hs : p ∈ s.terms := Classical.byContradiction (fun e => diff (iff_of_false h e))
    have := oneMore p _ _ (hits_nd s.nd z) (hits_nd r.nd z)
      (hits_mem.mpr ⟨hs,hz⟩) (fun e => h (hits_mem.mp e).1) (fun d hd => (eq d hd).symm)
    omega

theorem Expansion.test (r : Expansion b F) (p : Atom b) (z : G) (hz : p.carrier z)
    (only : ∀ d ∈ r.terms, d.carrier z → d = p) :
    F z ↔ p ∈ r.terms := by
  rw [r.parity]
  have sub : ∀ d ∈ hits r.terms z, d ∈ [p] := by
    intro d hd
    obtain ⟨hd,h⟩ := hits_mem.mp hd
    simp [only d hd h]
  have sz := sample_le _ _ (hits_nd r.nd z) sub
  simp only [List.length_cons,List.length_nil] at sz
  constructor
  · intro odd
    obtain ⟨d,hd⟩ := List.exists_mem_of_ne_nil (hits r.terms z) (by
      intro e; rw [e] at odd; contradiction)
    obtain ⟨mem,h⟩ := hits_mem.mp hd
    exact only d mem h ▸ mem
  · intro mem
    have lo := sample_le [p] _ (by simp) (fun d hd => by
      have e : d = p := by simpa using hd
      subst d; exact hits_mem.mpr ⟨mem,hz⟩ : ∀ d ∈ [p], d ∈ hits r.terms z)
    simp only [List.length_cons,List.length_nil] at lo
    omega

/-- Lemma 2.8, with a finite family parametrised by a list. -/
theorem detection {I : Type v} (indices : List I) (D : I → G → Prop)
    (r : ∀ i, Expansion b (D i)) (p : Atom b)
    (bound : ∀ i ∈ indices, ∀ d ∈ (r i).terms, d.height ≤ p.height) :
    ∃ z, p.carrier z ∧ ∀ i ∈ indices, (D i z ↔ p ∈ (r i).terms) := by
  obtain ⟨z,hz,only⟩ := isolate p (indices.flatMap fun i => (r i).terms) (by
    intro d hd pre
    obtain ⟨i,hi,mem⟩ := List.mem_flatMap.mp hd
    exact (b.strict _ p.ok _ d.ok pre).resolve_right (Nat.not_lt_of_ge (bound i hi d mem)))
  exact ⟨z,hz,fun i hi => (r i).test p z hz (fun d hd =>
    only d (List.mem_flatMap.mpr ⟨i,hi,hd⟩))⟩

theorem detectThree {X Y Z : G → Prop} (r : Expansion b X) (s : Expansion b Y)
    (t : Expansion b Z) (p : Atom b)
    (hr : ∀ d ∈ r.terms, d.height ≤ p.height)
    (hs : ∀ d ∈ s.terms, d.height ≤ p.height)
    (ht : ∀ d ∈ t.terms, d.height ≤ p.height) :
    ∃ z, (X z ↔ p ∈ r.terms) ∧ (Y z ↔ p ∈ s.terms) ∧ (Z z ↔ p ∈ t.terms) := by
  obtain ⟨z,hz,only⟩ := isolate p (r.terms ++ s.terms ++ t.terms) (by
    intro d hd pre
    apply (b.strict _ p.ok _ d.ok pre).resolve_right
    apply Nat.not_lt_of_ge
    simp only [List.mem_append] at hd
    exact hd.elim (fun h => h.elim (hr d) (hs d)) (ht d))
  exact ⟨z,r.test p z hz (fun d hd => only d (by simp [hd])),
    s.test p z hz (fun d hd => only d (by simp [hd])),
    t.test p z hz (fun d hd => only d (by simp [hd]))⟩

end Kropholler
