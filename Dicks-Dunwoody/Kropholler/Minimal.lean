import Kropholler.Corner
namespace Kropholler
open Grp
variable {G : Type u} [Grp G] {P Q H : Sub G} {A B D E : G → Prop} {g : G}
  {S : List G} {b : Basis G}
local postfix:max "⁻" => Grp.inverse

structure Minimum (H : Sub G) (A : G → Prop) (P : Sub G) (B : G → Prop)
    (r : Profile b S B) : Prop where
  adm : Admissible H A P B
  right : rightInv H A
  types : ∀ R ∈ b.types, Intersection H R
  profiles : ∀ R C, Admissible H A R C → Nonempty (Profile b S C)
  minimal : ∀ R C, Admissible H A R C → ∀ t : Profile b S C,
    r.rank ≤ t.rank ∧ (r.rank = t.rank → r.top.length ≤ t.top.length)

theorem chooseMinimum (S : List G) (conn : Connected S) (le : leftInv H A)
    (ri : rightInv H A) (al : almost H A) (pr : proper H A) :
    ∃ (b : Basis G) (P : Sub G) (B : G → Prop) (r : Profile b S B), Minimum H A P B r := by
  obtain ⟨b,ty,prof⟩ := profiles S conn H A le ri al
  have all : ∀ R C, Admissible H A R C → Nonempty (Profile b S C) :=
    fun _ _ h => prof _ h.alg h.prop.nonempty.1 h.prop.nonempty.2
  have alg : Algebra A A := by
    have e : (1:G)⁻ = 1 := by simpa using inv_mul (1:G)
    have t : tr 1 A = A := by funext x; simp [tr,e]
    simpa only [t] using Algebra.gen (A := A) 1
  have start : Admissible H A H A := ⟨fun _ h => h,alg,le,pr,al⟩
  obtain ⟨p⟩ := all _ _ start
  let fits := fun n m => ∃ R C, Admissible H A R C ∧
    ∃ t : Profile b S C, t.rank = n ∧ t.top.length = m
  obtain ⟨n,ex,lo⟩ := least (p := fun n => ∃ m, fits n m)
    ⟨_,_,_,_,start,p,rfl,rfl⟩
  obtain ⟨m,⟨P,B,h,r,rn,rm⟩,low⟩ := least ex
  refine ⟨b,P,B,r,h,ri,ty,all,?_⟩
  intro R C hc t
  rw [rn,rm]
  exact ⟨lo _ ⟨_,R,C,hc,t,rfl,rfl⟩,fun eq => low _ ⟨R,C,hc,t,eq.symm,rfl⟩⟩

theorem delta_left (le : leftInv P B) (s : G) : leftInv P (delta s B) := by
  intro p hp x
  simp [delta,assoc,le _ hp]

theorem topComm (r : Profile b S B) (le : leftInv P B) (al : almost P B)
    (s : G) (a : Atom b) (ha : (s,a) ∈ r.top) : Comm P a.stab := by
  obtain ⟨hs,mem,e⟩ := (r.spec _ _).mp ha
  exact ⟨(r.exp _ hs).lower P (delta_left le s) a mem,
    (r.exp _ hs).upper P (al s) a mem (by
      intro d hd pr
      apply (b.strict _ a.ok _ d.ok pr).resolve_right
      have h := r.bound _ hs d hd
      change ¬ a.height < d.height
      omega)⟩

theorem exclude (r : Profile b S B) (t : Profile b S D)
    (le : leftInv P B) (al : almost P B)
    (le' : leftInv Q D) (al' : almost Q D) (ne : ¬ Pre P Q) :
    ∀ k ∈ t.top, k ∉ r.top := by
  rintro ⟨s,a⟩ h k
  exact ne ((topComm r le al s a k).1.trans (topComm t le' al' s a h).2)

variable {r : Profile b S B}
theorem Minimum.descent (m : Minimum H A P B r) (hd : side B D) (he : side B E)
    (g : G) (miss : ¬ tr g E 1) (ne : ¬ Pre P (conj g P))
    (extra : ¬ D g ∨ Pre (conj g P) P)
    (s : Profile b S (tr g E)) (eq : s.rank = r.rank)
    (large : ¬ RelFin (meet P (conj g P)) (inter D (tr g E))) :
    ∃ t : Profile b S (inter D (tr g E)), t.rank = r.rank ∧
      r.top.length ≤ t.top.length ∧ (∀ k ∈ t.top, k ∉ r.top) ∧
      (∀ k ∈ t.top, k ∈ s.top) := by
  have adm := cornerAdm (m.adm.other hd) m.right (m.adm.other he) g miss extra large
  obtain ⟨t⟩ := m.profiles _ _ adm
  have cor : corner B (tr g E) (inter D (tr g E)) := ⟨_,_,hd,.inl rfl,rfl⟩
  obtain ⟨lo,cap⟩ := m.minimal _ _ adm t
  have hi := r.rank_le s t cor
  have same : r.rank = t.rank := by omega
  have ex := exclude r t m.adm.left m.adm.ai adm.left adm.ai
    (fun h => ne (h.trans (Below.pre (fun _ hx => hx.2))))
  exact ⟨t,same.symm,cap same,ex,fun k hk =>
    (r.top_sub s t cor same (eq.trans same) _ hk).resolve_left (ex _ hk)⟩

theorem otherProfile (r : Profile b S B) (he : side B E) (g : G) :
    ∃ s : Profile b S (tr g E), s.rank = r.rank ∧ s.top.length = r.top.length := by
  apply shiftProfile r g
  intro t z
  rw [delta_tr]
  rcases he with rfl | rfl
  · rfl
  · rw [delta_compl]

/-- Lemma 2.10(1). -/
theorem Minimum.incomparable (m : Minimum H A P B r) (hd : side B D) (he : side B E)
    (g : G) (miss : ¬ tr g E 1) (avoid : ¬ D g)
    (ne : ¬ Pre P (conj g P)) (rev : ¬ Pre (conj g P) P) :
    RelFin (meet P (conj g P)) (inter D (tr g E)) := by
  apply Classical.byContradiction
  intro large
  obtain ⟨s,eq,_⟩ := otherProfile r he g
  obtain ⟨t,_,_,_,sub⟩ := m.descent hd he g miss ne (.inl avoid) s eq large
  have adm := cornerAdm (m.adm.other hd) m.right (m.adm.other he) g miss (.inl avoid) large
  have k := m.adm.other he
  have ex := exclude s t (left_tr k.left g) (almost_tr k.ai g) adm.left adm.ai
    (fun h => rev (h.trans (Below.pre (fun _ hx => hx.1))))
  obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil t.top (by
    have := t.pos; intro e; rw [e] at this; contradiction)
  exact ex _ ha (sub _ ha)

/-- Lemma 2.10(2). -/
theorem Minimum.comparable (m : Minimum H A P B r) (he : side B E)
    (g : G) (miss : ¬ tr g E 1)
    (ne : ¬ Pre P (conj g P)) (rev : Pre (conj g P) P) :
    RelFin (meet P (conj g P)) (inter B (tr g E)) ∨
    RelFin (meet P (conj g P)) (inter (compl B) (tr g E)) := by
  apply Classical.byContradiction
  intro h
  obtain ⟨s,eq,cap⟩ := otherProfile r he g
  obtain ⟨c,ec,mc,hc,_⟩ := m.descent (D := B) (.inl rfl) he g miss ne (.inr rev)
    s eq (fun fin => h (.inl fin))
  obtain ⟨d,ed,md,hd,_⟩ := m.descent (D := compl B) (.inr rfl) he g miss ne (.inr rev)
    s eq (fun fin => h (.inr fin))
  exact capacity_contradiction r s c d eq.symm ec.symm ed.symm cap mc md hc hd

end Kropholler
