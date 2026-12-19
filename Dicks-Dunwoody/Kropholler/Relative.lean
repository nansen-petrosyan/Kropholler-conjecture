import Kropholler.Profile
namespace Kropholler
open Grp
variable {G : Type u} [Grp G] {P Q : Sub G} {A B : G → Prop}
local postfix:max "⁻" => Grp.inverse

theorem RelFin.sub (h : RelFin P A) (inc : ∀ x, B x → A x) : RelFin P B := by
  obtain ⟨l,hl⟩ := h
  exact ⟨l,fun x hx => hl x (inc x hx)⟩

theorem RelFin.change (h : RelFin P A) (inc : Below P Q) : RelFin Q A := by
  obtain ⟨l,hl⟩ := h
  refine ⟨l,?_⟩
  intro x hx
  obtain ⟨f,hf,hit⟩ := hl x hx
  exact ⟨_,hf,inc _ hit⟩

theorem RelFin.join (h : RelFin P A) (k : RelFin P B) : RelFin P (union A B) := by
  obtain ⟨l,hl⟩ := h
  obtain ⟨r,hr⟩ := k
  refine ⟨l ++ r,?_⟩
  intro x hx
  rcases hx with a | b
  · obtain ⟨f,hf,hit⟩ := hl x a
    exact ⟨_,List.mem_append.mpr (.inl hf),hit⟩
  · obtain ⟨f,hf,hit⟩ := hr x b
    exact ⟨_,List.mem_append.mpr (.inr hf),hit⟩

theorem RelFin.pieces {I : Type v} (l : List I) (D : I → G → Prop)
    (fin : ∀ i ∈ l, RelFin P (D i)) (cov : ∀ x, A x → ∃ i ∈ l, D i x) : RelFin P A := by
  suffices RelFin P (fun x => ∃ i ∈ l, D i x) from this.sub cov
  clear cov
  induction l with
  | nil => exact ⟨[],by simp⟩
  | cons a l ih =>
    apply ((fin a (by simp)).join (ih (fun i hi => fin i (by simp [hi])))).sub
    rintro x ⟨i,hi,hit⟩
    rcases List.mem_cons.mp hi with rfl | hi
    · exact .inl hit
    · exact .inr ⟨_,hi,hit⟩

theorem rc_same {f x y : G} (h : rc P f y) (k : rc P f x) : rc P y x := by
  have := P.prod k (P.rev h)
  simpa [rc,assoc] using this

theorem RelFin.both (h : RelFin P A) (k : RelFin Q A) : RelFin (meet P Q) A := by
  classical
  obtain ⟨l,hl⟩ := h
  obtain ⟨r,hr⟩ := k
  apply RelFin.pieces (l.flatMap fun f => r.map fun g => (f,g))
    (fun t x => rc P t.1 x ∧ rc Q t.2 x)
  · intro t _
    by_cases ex : ∃ y, rc P t.1 y ∧ rc Q t.2 y
    · obtain ⟨y,hy,hz⟩ := ex
      exact ⟨[y],fun x hx => ⟨y,by simp,rc_same hy hx.1,rc_same hz hx.2⟩⟩
    · exact ⟨[],fun x hx => (ex ⟨_,hx⟩).elim⟩
  · intro x hx
    obtain ⟨f,hf,h1⟩ := hl _ hx
    obtain ⟨g,hg,h2⟩ := hr _ hx
    exact ⟨(f,g),List.mem_flatMap.mpr ⟨_,hf,List.mem_map.mpr ⟨_,hg,rfl⟩⟩,h1,h2⟩

theorem RelFin.virtual (h : RelFin Q A) (le : Pre Q P) : RelFin P A := by
  obtain ⟨l,hl⟩ := h
  obtain ⟨r,hr⟩ := le
  refine ⟨l.flatMap fun f => r.map fun g => g⁻ * f,?_⟩
  intro x hx
  obtain ⟨f,hf,h1⟩ := hl _ hx
  obtain ⟨g,hg,_,h2⟩ := hr _ (Q.rev h1)
  exact ⟨_,List.mem_flatMap.mpr ⟨_,hf,List.mem_map.mpr ⟨_,hg,rfl⟩⟩,
    by simpa [rc,assoc] using P.rev h2⟩

theorem RelFin.translate (h : RelFin P A) (g : G) : RelFin (conj g P) (tr g A) := by
  obtain ⟨l,hl⟩ := h
  refine ⟨l.map (fun f => g*f),?_⟩
  intro x hx
  obtain ⟨f,hf,hit⟩ := hl _ hx
  refine ⟨_,List.mem_map.mpr ⟨_,hf,rfl⟩,?_⟩
  change g⁻ * (x * (g*f)⁻) * g ∈ P
  simpa [rc,assoc] using hit

theorem RelFin.pull (g : G) (h : RelFin (conj g P) (tr g A)) : RelFin P A := by
  obtain ⟨l,hl⟩ := h
  refine ⟨l.map (fun f => g⁻*f),?_⟩
  intro x hx
  obtain ⟨f,hf,hit⟩ := hl (g*x) (by simpa [tr] using hx)
  refine ⟨_,List.mem_map.mpr ⟨_,hf,rfl⟩,?_⟩
  change g⁻ * (g*x*f⁻) * g ∈ P at hit
  simpa [rc,assoc] using hit

theorem RelFin.right (h : RelFin P A) (f : G) : RelFin P (fun x => A (x*f⁻)) := by
  obtain ⟨l,hl⟩ := h
  refine ⟨l.map (fun g => g*f),?_⟩
  intro x hx
  obtain ⟨g,hg,hit⟩ := hl _ hx
  exact ⟨_,List.mem_map.mpr ⟨_,hg,rfl⟩,by simpa [rc,assoc] using hit⟩

theorem Algebra.translate (h : Algebra A B) (g : G) : Algebra A (tr g B) := by
  induction h with
  | gen t =>
    have eq : tr g (tr t A) = tr (g*t) A := by funext x; simp [tr,assoc]
    rw [eq]; exact .gen _
  | neg _ ih => exact .neg ih
  | cap _ _ ih ik => exact .cap ih ik

theorem delta_tr (g s : G) : delta s (tr g A) = tr g (delta s A) := by
  funext x; simp [tr,delta,assoc]

theorem left_tr (h : leftInv P A) (g : G) : leftInv (conj g P) (tr g A) := by
  intro q hq x
  simpa [tr,assoc] using h _ hq (g⁻*x)

theorem almost_tr (h : almost P A) (g : G) : almost (conj g P) (tr g A) := by
  intro s; rw [delta_tr]; exact (h s).translate g

theorem proper_tr (h : proper P A) (g : G) : proper (conj g P) (tr g A) :=
  ⟨fun k => h.1 (RelFin.pull g k),fun k => h.2 (RelFin.pull g k)⟩

theorem delta_compl (A : G → Prop) (s : G) : delta s (compl A) = delta s A := by
  funext x; apply propext; unfold delta compl; grind

theorem proper_compl (h : proper P A) : proper P (compl A) :=
  ⟨h.2,fun k => h.1 (k.sub (fun _ ha hn => hn ha))⟩

theorem proper.nonempty (h : proper P A) : (∃ x, A x) ∧ (∃ y, ¬ A y) :=
  ⟨Classical.byContradiction fun bad => h.1 ⟨[],fun x hx => (bad ⟨x,hx⟩).elim⟩,
   Classical.byContradiction fun bad => h.2 ⟨[],fun x hx => (bad ⟨x,hx⟩).elim⟩⟩

end Kropholler
