import Kropholler.Boundary
namespace Kropholler
open Grp
variable {G : Type u} [Grp G]
local postfix:max "⁻" => Grp.inverse

inductive Intersection (H : Sub G) : Sub G → Prop where
  | single (g : G) : Intersection H (conj g H)
  | both {P Q} : Intersection H P → Intersection H Q → Intersection H (meet P Q)

theorem sub_ext {P Q : Sub G} (e : ∀ x, x ∈ P ↔ x ∈ Q) : P = Q := by
  cases P; cases Q
  congr
  exact funext fun x => propext (e x)

@[simp] theorem mem_meet {x : G} {P Q : Sub G} : x ∈ meet P Q ↔ x ∈ P ∧ x ∈ Q := Iff.rfl

theorem closeList (H : Sub G) (l : List (Sub G)) (h : ∀ P ∈ l, Intersection H P) :
    ∃ ks, Closed ks ∧ (∀ P ∈ ks, Intersection H P) ∧ ∀ P ∈ l, P ∈ ks := by
  induction l with
  | nil => exact ⟨[],by simp [Closed],by simp,by simp⟩
  | cons P l ih =>
    obtain ⟨ks,cl,gen,inc⟩ := ih (fun Q hq => h Q (by simp [hq]))
    have hp := h P (by simp)
    let r := P :: (ks ++ ks.map (meet P))
    have mem : ∀ Q, Q ∈ r ↔ Q = P ∨ Q ∈ ks ∨ ∃ R ∈ ks, meet P R = Q := by
      intro Q; simp [r]
    refine ⟨r,?_,?_,?_⟩
    · intro A ha B hb
      rw [mem] at ha hb ⊢
      rcases ha with rfl | ha | ⟨a,ha,rfl⟩ <;> rcases hb with rfl | hb | ⟨b,hb,rfl⟩
      · exact .inl (sub_ext (by simp))
      · exact .inr (.inr ⟨_,hb,rfl⟩)
      · exact .inr (.inr ⟨_,hb,sub_ext (by simp)⟩)
      · exact .inr (.inr ⟨_,ha,sub_ext (by simp [and_comm])⟩)
      · exact .inr (.inl (cl _ ha _ hb))
      · exact .inr (.inr ⟨_,cl _ ha _ hb,sub_ext (by simp [and_left_comm])⟩)
      · exact .inr (.inr ⟨_,ha,sub_ext (by simp [and_assoc,and_comm,and_left_comm])⟩)
      · exact .inr (.inr ⟨_,cl _ ha _ hb,sub_ext (by simp [and_assoc])⟩)
      · exact .inr (.inr ⟨_,cl _ ha _ hb,sub_ext (by simp [and_assoc,and_left_comm,and_comm])⟩)
    · intro Q hq
      rcases (mem Q).mp hq with rfl | he | ⟨R,hr,rfl⟩
      · exact hp
      · exact gen _ he
      · exact .both hp (gen _ hr)
    · intro Q hq
      rw [mem]
      exact (List.mem_cons.mp hq).imp_right (fun hq => .inl (inc _ hq))

def strip (H : Sub G) (u f x : G) : Prop := ∃ h, h ∈ H ∧ x = u*h*f

theorem span_strip {H : Sub G} {u f : G} {ks : List (Sub G)}
    (h : conj f⁻ H ∈ ks) : Span ks (strip H u f) := by
  apply (Span.cos _ (u*f) h).ext
  intro x
  change _ ↔ (f⁻)⁻ * ((u*f)⁻ * x) * f⁻ ∈ H
  simp only [inv_inv,inv_product,assoc,redo]
  constructor
  · rintro ⟨a,ha,rfl⟩
    simpa [← assoc] using ha
  · intro hx
    exact ⟨_,hx,by simp [assoc]⟩

theorem delta_cover {A : G → Prop} {H : Sub G} (le : leftInv H A) (al : almost H A)
    (s : G) : ∃ fs : List G, ∀ x, delta s A x ↔ ∃ f ∈ fs, rc H f x := by
  classical
  obtain ⟨fs,hfs⟩ := al s
  refine ⟨fs.filter (fun f => decide (delta s A f)),?_⟩
  intro x
  have same : ∀ f, rc H f x → (delta s A x ↔ delta s A f) := by
    intro f hf
    have e := le _ hf f
    have d := le _ hf (f*s)
    rw [redoR] at e
    rw [← assoc,redoR] at d
    simp [delta,e,d]
  constructor
  · intro hx
    obtain ⟨f,hf,h⟩ := hfs x hx
    exact ⟨f,List.mem_filter.mpr ⟨hf,decide_eq_true ((same f h).mp hx)⟩,h⟩
  · rintro ⟨f,hf,h⟩
    exact (same f h).mpr (of_decide_eq_true (List.mem_filter.mp hf).2)

section
variable {H : Sub G} {A : G → Prop} {ks : List (Sub G)}
variable (E : G → List G)
variable (he : ∀ t x, delta t A x ↔ ∃ f ∈ E t, rc H f x)
include he in
theorem stripEval (ri : rightInv H A) (cl : Closed ks) (u f r : G)
    (hf : conj f⁻ H ∈ ks) (hq : ∀ q ∈ E (f*r), conj (q*f)⁻ H ∈ ks)
    {B : G → Prop} (hb : Algebra A B) :
    Span ks (inter (strip H u f) (fun x => B (x*r))) := by
  have base : Span ks (strip H u f) := span_strip hf
  induction hb with
  | neg _ ih =>
    apply (base.diff cl ih).ext
    intro x; simp [inter,compl]; grind
  | cap _ _ ih ik =>
    apply (ih.cap cl ik).ext
    intro x; simp [inter]; grind
  | gen t =>
    let W := fun x => delta (f*r) A (t⁻ * (x*f⁻))
    have eq : ∀ x, W x ↔ ∃ q ∈ E (f*r), strip H t (q*f) x := by
      intro x
      unfold W
      rw [he]
      constructor
      · rintro ⟨q,hq',a⟩
        exact ⟨q,hq',_,a,by simp [rc,← assoc]⟩
      · rintro ⟨q,hq',b,hb,rfl⟩
        exact ⟨q,hq',by simpa [rc,← assoc] using hb⟩
    have sw : Span ks W := by
      apply Span.localize cl (E (f*r)) (fun q => strip H t (q*f)) W
        (fun x hx => (eq x).mp hx)
      intro q hm
      apply (span_strip (u := t) (hq q hm)).ext
      intro x
      exact ⟨And.left, fun hx => ⟨hx,(eq x).mpr ⟨_,hm,hx⟩⟩⟩
    have test : ∀ x, strip H u f x → (W x ↔ ¬ (A (t⁻ * u) ↔ tr t A (x*r))) := by
      rintro _ ⟨b,hb,rfl⟩
      unfold W delta tr
      rw [undoR,← assoc t⁻ u b,ri _ _ hb]
      simp [assoc]
    by_cases c : A (t⁻ * u)
    · apply (base.diff cl sw).ext
      intro x
      unfold inter compl
      by_cases h : strip H u f x
      · simp [test x h,c]
      · simp [h]
    · apply (base.cap cl sw).ext
      intro x
      unfold inter
      by_cases h : strip H u f x
      · simp [test x h,c]
      · simp [h]

include he in
theorem boundaryStrips {B : G → Prop} (hb : Algebra A B) (s : G) :
    ∃ us : List G, ∀ x, delta s B x → ∃ u ∈ us, ∃ f ∈ E s, strip H u f x := by
  induction hb with
  | gen t =>
    refine ⟨[t],?_⟩
    intro x h
    have hx : delta s A (t⁻ * x) := by simpa [delta,tr,assoc] using h
    obtain ⟨f,hf,a⟩ := (he _ _).mp hx
    exact ⟨t,by simp,f,hf,_,a,by simp [← assoc]⟩
  | neg _ ih =>
    obtain ⟨us,h⟩ := ih
    exact ⟨us,fun x hx => h x (by simp only [delta,compl] at *; grind)⟩
  | @cap B C _ _ ih ik =>
    obtain ⟨us,h⟩ := ih
    obtain ⟨vs,k⟩ := ik
    refine ⟨us ++ vs,?_⟩
    intro x hx
    have d : delta s B x ∨ delta s C x := by unfold delta inter at *; grind
    rcases d with d | d
    · obtain ⟨u,hu,hf⟩ := h x d
      exact ⟨u,List.mem_append.mpr (.inl hu),hf⟩
    · obtain ⟨u,hu,hf⟩ := k x d
      exact ⟨u,List.mem_append.mpr (.inr hu),hf⟩

end

/-- Lemma 2.3. The list ks is chosen before quantifying over the Boolean algebra. -/
theorem uniformCosetAlgebra (S : List G) (H : Sub G) (A : G → Prop)
    (le : leftInv H A) (ri : rightInv H A) (al : almost H A) :
    ∃ ks : List (Sub G), Closed ks ∧ (∀ P ∈ ks, Intersection H P) ∧
      ∀ B, Algebra A B → ∀ s ∈ S, Span ks (delta s B) := by
  let E := fun t => (delta_cover le al t).choose
  have he : ∀ t x, delta t A x ↔ ∃ f ∈ E t, rc H f x :=
    fun t => (delta_cover le al t).choose_spec
  let seeds := S.flatMap fun s => (E s).flatMap fun f =>
    f⁻ :: ((E f ++ E (f*s)).map fun q => (q*f)⁻)
  obtain ⟨ks,cl,types,inc⟩ := closeList H (seeds.map (fun g => conj g H)) (by
    intro P hp; obtain ⟨g,_,rfl⟩ := List.mem_map.mp hp; exact .single g)
  refine ⟨ks,cl,types,?_⟩
  intro B hb s hs
  obtain ⟨us,hu⟩ := boundaryStrips E he hb s
  apply Span.localize cl (us.flatMap fun u => (E s).map fun f => (u,f))
    (fun p => strip H p.1 p.2) (delta s B)
  · intro x hx
    obtain ⟨u,mem,f,hf,hit⟩ := hu x hx
    exact ⟨(u,f),List.mem_flatMap.mpr ⟨_,mem,List.mem_map.mpr ⟨_,hf,rfl⟩⟩,hit⟩
  intro p hp
  obtain ⟨u,_,mem⟩ := List.mem_flatMap.mp hp
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp mem
  have sub : ∀ g ∈ f⁻ :: ((E f ++ E (f*s)).map fun q => (q*f)⁻), conj g H ∈ ks :=
    fun g hg => inc _ (List.mem_map.mpr ⟨g,List.mem_flatMap.mpr
      ⟨s,hs,List.mem_flatMap.mpr ⟨_,hf,hg⟩⟩,rfl⟩)
  have both : ∀ r, r = 1 ∨ r = s → Span ks (inter (strip H u f) (fun x => B (x*r))) := by
    intro r hr
    apply stripEval E he ri cl u f r (sub _ (by simp)) _ hb
    intro q hq
    apply sub
    apply List.mem_cons.mpr
    right
    apply List.mem_map.mpr
    refine ⟨q,List.mem_append.mpr ?_,rfl⟩
    rcases hr with rfl | rfl
    · left; simpa using hq
    · exact .inr hq
  apply ((both 1 (.inl rfl)).add (both s (.inr rfl))).ext
  intro x
  simp only [inter,delta,symmDiff,right_unit]
  grind
end Kropholler
