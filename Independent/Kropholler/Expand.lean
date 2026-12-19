import Kropholler.Index
namespace Kropholler
variable {G : Type u} [Grp G] {b : Basis G} {F Y : G → Prop}

theorem toggle (r : Expansion b F) (p : Atom b) :
    Nonempty (Expansion b (symmDiff p.carrier F)) := by
  classical
  by_cases hp : p ∈ r.terms
  · let t := r.terms.filter fun a => decide (a ≠ p)
    have nd : t.Nodup := List.Pairwise.filter _ r.nd
    refine ⟨⟨t,nd,?_⟩⟩
    intro z
    have eq : ∀ d, d ≠ p → (d ∈ hits r.terms z ↔ d ∈ hits t z) := by
      intro d h; simp [hits_mem,t,h]
    unfold symmDiff
    rw [r.parity]
    by_cases hit : p.carrier z
    · have step := oneMore p _ _ (hits_nd r.nd z) (hits_nd nd z)
        (hits_mem.mpr ⟨hp,hit⟩) (by simp [hits_mem,t]) eq
      simp only [hit, true_iff, step]
      omega
    · have all : ∀ d, d ∈ hits r.terms z ↔ d ∈ hits t z := by
        intro d
        by_cases h : d = p
        · subst d; simp [hits_mem,hit]
        · exact eq d h
      have u := sample_le _ _ (hits_nd r.nd z) (fun d => (all d).mp)
      have v := sample_le _ _ (hits_nd nd z) (fun d => (all d).mpr)
      simp [hit,Nat.le_antisymm u v]
  · refine ⟨⟨p::r.terms,List.nodup_cons.mpr ⟨hp,r.nd⟩,?_⟩⟩
    intro z
    unfold symmDiff
    rw [r.parity]
    by_cases hit : p.carrier z <;> simp [hits,hit] <;> omega

theorem addExpansion (r : Expansion b F) (s : Expansion b Y) :
    Nonempty (Expansion b (symmDiff F Y)) := by
  classical
  suffices ∀ l : List (Atom b), ∀ X : G → Prop,
      (∀ z, X z ↔ (hits l z).length % 2 = 1) → Nonempty (Expansion b (symmDiff X Y)) from
    this _ _ r.parity
  intro l
  induction l with
  | nil =>
    intro X hx
    have e : symmDiff X Y = Y := by funext z; simp [symmDiff,hx,hits]
    rw [e]
    exact ⟨s⟩
  | cons p l ih =>
    intro X hx
    let Z := fun z => (hits l z).length % 2 = 1
    obtain ⟨w⟩ := ih Z (fun _ => Iff.rfl)
    have e : symmDiff X Y = symmDiff p.carrier (symmDiff Z Y) := by
      funext z
      apply propext
      simp only [symmDiff,hx,Z]
      by_cases h : p.carrier z <;> by_cases k : Y z <;> simp [hits,h,k] <;> omega
    rw [e]
    exact toggle w p

theorem expandCoset {ks : List (Sub G)} (cl : Closed ks) (P : Sub G)
    (x : G) (hp : P ∈ ks) : Nonempty (Expansion (makeBasis ks cl) (lc P x)) := by
  let N := normal ks P
  let b := makeBasis ks cl
  have mem : N ∈ b.types := List.mem_map.mpr ⟨_,hp,rfl⟩
  let atom := fun f : G => (⟨N,mem,lc N (x*f),⟨_,rfl⟩⟩ : Atom b)
  obtain ⟨fs,cov⟩ := (normal_mem cl hp).2
  let ok := fun a => ∃ f ∈ fs, f ∈ P ∧ atom f = a
  obtain ⟨l,nd,hl⟩ := max_sample (bound_of_cover ok (fs.map atom) (by
    rintro a ⟨f,hf,_,rfl⟩; exact List.mem_map.mpr ⟨_,hf,rfl⟩))
  refine ⟨⟨l,nd,?_⟩⟩
  intro z
  have hit : ∀ d ∈ hits l z, d.P = N ∧ d.carrier = lc N z ∧ lc P x z := by
    intro d hd
    obtain ⟨h,k⟩ := hits_mem.mp hd
    obtain ⟨f,_,hf,rfl⟩ := (hl d).mp h
    change lc N (x*f) z at k
    refine ⟨rfl,lc_same k,?_⟩
    have u := P.prod hf (normal_below hp _ k)
    simpa [lc,Grp.assoc] using u
  constructor
  · intro hx
    obtain ⟨f,hf,hm,hz⟩ := cov _ hx
    have hh : atom f ∈ hits l z := by
      apply hits_mem.mpr
      refine ⟨(hl _).mpr ⟨_,hf,hm,rfl⟩,?_⟩
      change lc N (x*f) z
      simpa [lc,N,Grp.assoc] using hz
    have sz := sample_le (hits l z) [atom f] (hits_nd nd z) (by
      intro d hd
      obtain ⟨e,a,_⟩ := hit d hd
      have eq : d = atom f := Atom.ext e (a.trans (hit _ hh).2.1.symm)
      simp [eq])
    have lo := sample_le [atom f] (hits l z) (by simp) (by simpa using hh)
    simp only [List.length_cons,List.length_nil] at sz lo
    omega
  · intro odd
    obtain ⟨d,hd⟩ := List.exists_mem_of_ne_nil (hits l z) (by intro e; rw [e] at odd; contradiction)
    exact (hit d hd).2.2

theorem expand {ks : List (Sub G)} (cl : Closed ks) (h : Span ks F) :
    Nonempty (Expansion (makeBasis ks cl) F) := by
  induction h with
  | zero => exact ⟨⟨[],by simp,by simp [hits]⟩⟩
  | cos P x hp => exact expandCoset cl P x hp
  | add _ _ ih ik =>
    obtain ⟨r⟩ := ih
    obtain ⟨s⟩ := ik
    exact addExpansion r s

end Kropholler
