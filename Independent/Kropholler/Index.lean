import Kropholler.Stabilisers

namespace Kropholler
open Grp
variable {G : Type u} [Grp G] {P Q R : Sub G}
local postfix:max "⁻" => Grp.inverse

def Below (P Q : Sub G) : Prop := ∀ x : G, x ∈ P → x ∈ Q
def Comm (P Q : Sub G) := Pre P Q ∧ Pre Q P

theorem Below.pre (h : Below P Q) : Pre P Q := by
  refine ⟨[1],fun x hx => ⟨1,by simp,P.id,?_⟩⟩
  have e : (1:G)⁻ = 1 := by simpa using inv_mul (1:G)
  simpa [lc,e] using h _ hx

theorem Pre.refl (P : Sub G) : Pre P P := Below.pre (fun _ h => h)

theorem recenter (fs : List G) (h : ∀ x, x ∈ P → ∃ f ∈ fs, lc Q f x) : Pre P Q := by
  classical
  have pick : ∀ f, ∃ y, (∃ x, x ∈ P ∧ lc Q f x) → y ∈ P ∧ lc Q f y := by
    intro f
    by_cases he : ∃ x, x ∈ P ∧ lc Q f x
    · exact ⟨he.choose, fun _ => he.choose_spec⟩
    · exact ⟨1, fun hx => (he hx).elim⟩
  refine ⟨fs.map (fun f => (pick f).choose),?_⟩
  intro x hx
  obtain ⟨f,hf,hit⟩ := h x hx
  obtain ⟨hy,z⟩ := (pick f).choose_spec ⟨x,hx,hit⟩
  exact ⟨_,List.mem_map.mpr ⟨f,hf,rfl⟩,hy,by rw [← lc_same z]; exact hit⟩

theorem Pre.trans (a : Pre P Q) (b : Pre Q R) : Pre P R := by
  obtain ⟨fs,h⟩ := a
  obtain ⟨gs,k⟩ := b
  apply recenter (fs.flatMap fun f => gs.map fun g => f*g)
  intro x hx
  obtain ⟨f,hf,_,hfx⟩ := h x hx
  obtain ⟨g,hg,_,hgx⟩ := k _ hfx
  exact ⟨f*g,List.mem_flatMap.mpr ⟨_,hf,List.mem_map.mpr ⟨_,hg,rfl⟩⟩,
    by simpa [lc,assoc] using hgx⟩

theorem Pre.inter (a : Pre P Q) (b : Pre P R) : Pre P (meet Q R) := by
  classical
  obtain ⟨fs,h⟩ := a
  obtain ⟨gs,k⟩ := b
  have pick : ∀ t : G × G, ∃ y, (∃ x, lc Q t.1 x ∧ lc R t.2 x) →
      lc Q t.1 y ∧ lc R t.2 y := by
    intro t
    by_cases he : ∃ x, lc Q t.1 x ∧ lc R t.2 x
    · exact ⟨he.choose, fun _ => he.choose_spec⟩
    · exact ⟨1, fun hx => (he hx).elim⟩
  apply recenter (fs.flatMap fun f => gs.map fun g => (pick (f,g)).choose)
  intro x hx
  obtain ⟨f,hf,_,hfx⟩ := h x hx
  obtain ⟨g,hg,_,hgx⟩ := k x hx
  obtain ⟨l,r⟩ := (pick (f,g)).choose_spec ⟨x,hfx,hgx⟩
  exact ⟨_,List.mem_flatMap.mpr ⟨_,hf,List.mem_map.mpr ⟨_,hg,rfl⟩⟩,
    (lc_same l ▸ hfx : lc Q (pick (f,g)).choose x),
    (lc_same r ▸ hgx : lc R (pick (f,g)).choose x)⟩

noncomputable def lowerTypes (ks : List (Sub G)) (P : Sub G) : List (Sub G) :=
  letI := Classical.propDecidable
  ks.filter fun R => decide (Pre R P)

theorem lower_mono (ks : List (Sub G)) (h : Pre P Q) :
    (lowerTypes ks P).length ≤ (lowerTypes ks Q).length ∧
    (Q ∈ ks → ¬ Pre Q P → (lowerTypes ks P).length < (lowerTypes ks Q).length) := by
  classical
  induction ks with
  | nil => simp [lowerTypes]
  | cons R ks ih =>
    unfold lowerTypes at *
    by_cases rp : Pre R P
    · have rq := rp.trans h
      simp [rp,rq]
      constructor
      · exact ih.1
      · intro mem ne
        rcases mem with rfl | mem
        · contradiction
        · exact ih.2 mem ne
    · by_cases rq : Pre R Q
      · simp [rp,rq]; have := ih.1; omega
      · simp [rp,rq]
        exact ⟨ih.1,fun mem ne => ih.2 (mem.resolve_left (by
          intro eq; subst R; exact rq (.refl _))) ne⟩

theorem Comm.flip (h : Comm P Q) : Comm Q P := ⟨h.2,h.1⟩
theorem Comm.chain (h : Comm P Q) (k : Comm Q R) : Comm P R :=
  ⟨h.1.trans k.1,k.2.trans h.2⟩

def normal (ks : List (Sub G)) (P : Sub G) : Sub G where
  holds x := ∀ Q ∈ ks, Comm P Q → x ∈ Q
  id Q _ _ := Q.id
  prod ha hb Q hq e := Q.prod (ha Q hq e) (hb Q hq e)
  rev ha Q hq e := Q.rev (ha Q hq e)

theorem normal_eq (ks : List (Sub G)) (h : Comm P Q) :
    normal ks P = normal ks Q := by
  apply sub_ext
  intro x
  exact ⟨fun hx R hr c => hx R hr (h.chain c),fun hx R hr c => hx R hr (h.flip.chain c)⟩

theorem normal_below {ks : List (Sub G)} (hp : P ∈ ks) : Below (normal ks P) P :=
  fun _ hx => hx _ hp ⟨.refl _,.refl _⟩

theorem normal_mem {ks : List (Sub G)} (cl : Closed ks) (hp : P ∈ ks) :
    normal ks P ∈ ks ∧ Pre P (normal ks P) := by
  classical
  suffices ∀ l : List (Sub G), (∀ R ∈ l, R ∈ ks) →
      meet P (normal l P) ∈ ks ∧ Pre P (meet P (normal l P)) by
    have eq : meet P (normal ks P) = normal ks P := by
      apply sub_ext; intro x
      exact ⟨And.right,fun h => ⟨normal_below hp x h,h⟩⟩
    simpa only [eq] using this ks (fun _ h => h)
  intro l
  induction l with
  | nil =>
    have eq : meet P (normal [] P) = P := by
      apply sub_ext; intro x
      exact ⟨And.left,fun h => ⟨h,by intro Q hq; contradiction⟩⟩
    rw [eq]
    exact fun _ => ⟨hp,.refl _⟩
  | cons Q l ih =>
    intro sub
    obtain ⟨mem,pr⟩ := ih (fun R h => sub _ (by simp [h]))
    have e : ∀ x, x ∈ normal (Q::l) P ↔ (Comm P Q → x ∈ Q) ∧ x ∈ normal l P := by
      intro x
      constructor
      · exact fun h => ⟨h _ (by simp),fun R hr => h _ (by simp [hr])⟩
      · rintro ⟨a,d⟩ R hr
        rcases List.mem_cons.mp hr with rfl | h
        · exact a
        · exact d _ h
    by_cases c : Comm P Q
    · have eq : meet P (normal (Q::l) P) = meet (meet P (normal l P)) Q :=
        sub_ext (by simp [e,c,and_assoc,and_left_comm,and_comm])
      rw [eq]
      exact ⟨cl _ mem _ (sub Q (by simp)),pr.inter c.1⟩
    · have eq : meet P (normal (Q::l) P) = meet P (normal l P) := sub_ext (by simp [e,c])
      rw [eq]
      exact ⟨mem,pr⟩

noncomputable def makeBasis (ks : List (Sub G)) (cl : Closed ks) : Basis G where
  types := ks.map (normal ks)
  ht P := (lowerTypes ks P).length
  strict := by
    intro A ha B hb h
    obtain ⟨P,hp,rfl⟩ := List.mem_map.mp ha
    obtain ⟨Q,hq,rfl⟩ := List.mem_map.mp hb
    by_cases rev : Pre (normal ks Q) (normal ks P)
    · exact .inl (normal_eq ks
        ⟨((normal_mem cl hp).2.trans h).trans (normal_below hq).pre,
          ((normal_mem cl hq).2.trans rev).trans (normal_below hp).pre⟩)
    · exact .inr ((lower_mono ks h).2 (normal_mem cl hq).1 rev)

end Kropholler
