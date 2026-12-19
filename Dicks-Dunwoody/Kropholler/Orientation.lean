import Kropholler.Avoid
namespace Kropholler
namespace Orientation

/- With a fixed principal orientation as origin, a vertex records exactly
the walls whose choices have changed. -/
variable {R : Type u} {W : Type v}
def FiniteSet (X : W → Prop) : Prop := ∃ l : List W, ∀ w, X w → w ∈ l

def Small (T : Moves R W) (w : W) := FiniteSet (fun z => ∃ a, T.act a w = z)

def gate (T : Moves R W) (X : W → Prop) (w : W) := X w ∧ Small T w

def push (T : Moves R W) (a : R) (X : W → Prop) (w : W) :=
  ∃ m, X m ∧ T.act a m = w

def FiniteOrbit (T : Moves R W) (X : W → Prop) : Prop :=
  ∃ l : List (W → Prop), ∀ a, push T a X ∈ l

theorem push_at (T : Moves R W) (a : R) (X : W → Prop) (w : W) :
    push T a X w ↔ X (T.act (T.inv a) w) := by
  constructor
  · rintro ⟨m,hm,rfl⟩; rwa [T.undo]
  · intro h
    refine ⟨_,h,?_⟩
    have e := T.undo (T.inv a) (T.act a (T.act (T.inv a) w))
    rw [T.undo a,T.undo] at e
    exact e.symm

theorem pullback (T : Moves R W) (a : R) (X : W → Prop) :
    push T (T.inv a) (push T a X) = X := by
  funext w
  apply propext
  constructor
  · rintro ⟨m,⟨z,hz,rfl⟩,rfl⟩; rwa [T.undo]
  · intro h; exact ⟨_,⟨_,h,rfl⟩,T.undo a w⟩

theorem small_move (T : Moves R W) (a : R) (w : W) :
    Small T (T.act a w) ↔ Small T w := by
  constructor
  · rintro ⟨l,h⟩
    refine ⟨l,?_⟩
    rintro z ⟨b,rfl⟩
    exact h _ ⟨T.mul b (T.inv a),by rw [T.comp,T.undo]⟩
  · rintro ⟨l,h⟩
    refine ⟨l,?_⟩
    rintro z ⟨b,rfl⟩
    exact h _ ⟨T.mul b a,T.comp _ _ _⟩

theorem boundedImages {I : Type u} (s : List W) (X : I → W → Prop)
    (sub : ∀ i w, X i w → w ∈ s) : ∃ l : List (W → Prop), ∀ i, X i ∈ l := by
  classical
  induction s generalizing X with
  | nil =>
    refine ⟨[fun _ => False],?_⟩
    intro i
    have e : X i = fun _ => False := by funext w; simp; intro h; exact List.not_mem_nil (sub i w h)
    rw [e]; simp
  | cons w s ih =>
    let Y := fun i z => X i z ∧ z ≠ w
    obtain ⟨l,h⟩ := ih Y (fun i z hz => (List.mem_cons.mp (sub i z hz.1)).resolve_left hz.2)
    refine ⟨l ++ l.map (fun f z => z = w ∨ f z),?_⟩
    intro i
    rw [List.mem_append]
    by_cases hw : X i w
    · right
      apply List.mem_map.mpr
      refine ⟨_,h i,?_⟩
      funext z; by_cases e : z = w <;> simp [Y,e,hw]
    · left
      have e : X i = Y i := by
        funext z; by_cases eq : z = w <;> simp [Y,eq,hw]
      rw [e]; exact h i

theorem combine {I : Type u} (l : List I) (p : I → W → Prop)
    (h : ∀ i ∈ l, FiniteSet (p i)) :
    FiniteSet (fun w => ∃ i ∈ l, p i w) := by
  induction l with
  | nil => exact ⟨[],by simp⟩
  | cons i l ih =>
    obtain ⟨s,hs⟩ := h i (by simp)
    obtain ⟨t,ht⟩ := ih (fun j hj => h _ (by simp [hj]))
    refine ⟨s ++ t,?_⟩
    rintro w ⟨j,hj,hw⟩
    rcases List.mem_cons.mp hj with rfl | hj
    · exact List.mem_append.mpr (.inl (hs _ hw))
    · exact List.mem_append.mpr (.inr (ht _ ⟨_,hj,hw⟩))

theorem orbit_iff (T : Moves R W) {X : W → Prop} (fin : FiniteSet X) :
    FiniteOrbit T X ↔ ∀ w, X w → Small T w := by
  classical
  obtain ⟨s,hs⟩ := fin
  constructor
  · rintro ⟨l,h⟩ w hw
    let images := l.filter (fun Y => decide (∃ a, push T a X = Y))
    have each : ∀ Y ∈ images, FiniteSet Y := by
      intro Y mem
      obtain ⟨a,rfl⟩ := of_decide_eq_true (List.mem_filter.mp mem).2
      refine ⟨s.map (T.act a),?_⟩
      rintro z ⟨m,hm,rfl⟩; exact List.mem_map.mpr ⟨_,hs _ hm,rfl⟩
    obtain ⟨t,ht⟩ := combine images id each
    refine ⟨t,?_⟩
    rintro z ⟨a,rfl⟩
    exact ht _ ⟨_,List.mem_filter.mpr ⟨h a,decide_eq_true ⟨a,rfl⟩⟩,w,hw,rfl⟩
  · intro small
    let l := s.filter fun w => decide (X w)
    obtain ⟨t,ht⟩ := combine l (fun w z => ∃ a, T.act a w = z)
      (fun w hw => small w (of_decide_eq_true (List.mem_filter.mp hw).2))
    apply boundedImages t (fun a => push T a X)
    rintro a z ⟨m,hm,rfl⟩
    exact ht _ ⟨_,List.mem_filter.mpr ⟨hs _ hm,decide_eq_true hm⟩,a,rfl⟩

theorem gate_finite (T : Moves R W) {X : W → Prop} (fin : FiniteSet X) :
    FiniteSet (gate T X) ∧ FiniteOrbit T (gate T X) := by
  obtain ⟨s,h⟩ := fin
  have f : FiniteSet (gate T X) := ⟨s,fun w hw => h _ hw.1⟩
  exact ⟨f,(orbit_iff T f).mpr (fun _ hw => hw.2)⟩

theorem finite_reps {I : Type u} {Y : Type v} [Nonempty I] (f : I → Y)
    (l : List Y) (h : ∀ i, f i ∈ l) : ∃ s : List I, ∀ i, ∃ a ∈ s, f a = f i := by
  classical
  have pick : ∀ y, ∃ a, (∃ i, f i = y) → f a = y := by
    intro y
    by_cases he : ∃ i, f i = y
    · exact ⟨he.choose,fun _ => he.choose_spec⟩
    · exact ⟨Classical.choice (inferInstance : Nonempty I),fun e => (he e).elim⟩
  exact ⟨l.map fun y => (pick y).choose,fun i =>
    ⟨_,List.mem_map.mpr ⟨_,h i,rfl⟩,(pick _).choose_spec ⟨i,rfl⟩⟩⟩

theorem compose (T : Moves R W) (a b : R) (X : W → Prop) :
    push T (T.mul a b) X = push T a (push T b X) := by
  funext w; apply propext
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact ⟨_,⟨_,hz,rfl⟩,(T.comp a b z).symm⟩
  · rintro ⟨_,⟨z,hz,rfl⟩,rfl⟩
    exact ⟨_,hz,T.comp a b z⟩

theorem restore (T : Moves R W) (a : R) (w : W) :
    T.act a (T.act (T.inv a) w) = w := by
  have e := T.undo (T.inv a) (T.act a (T.act (T.inv a) w))
  rw [T.undo a,T.undo] at e
  exact e.symm

/-- Simultaneous approximation, even when the gate has a nontrivial finite orbit. -/
theorem approximate (T : Moves R W) {X : W → Prop} (fin : FiniteSet X) (l : List W) :
    ∃ a, push T a (gate T X) = gate T X ∧
      ∀ w ∈ l, (push T a X w ↔ gate T X w) := by
  classical
  letI : Nonempty R := ⟨T.one⟩
  obtain ⟨ys,hys⟩ := (gate_finite T fin).2
  obtain ⟨as,has⟩ := finite_reps (fun a => push T a (gate T X)) ys hys
  obtain ⟨s,hs⟩ := fin
  let ms := s.filter fun m => decide (¬ Small T m)
  have inf : ∀ m ∈ ms, T.Escapes m := by
    intro m hm ls
    have hn := of_decide_eq_true (List.mem_filter.mp hm).2
    apply Classical.byContradiction
    intro bad
    apply hn
    refine ⟨ls,?_⟩
    rintro z ⟨a,rfl⟩
    exact Classical.byContradiction fun h => bad ⟨a,h⟩
  obtain ⟨g,hg⟩ := T.avoid ms inf (as.flatMap fun a => l.map (T.act a))
  obtain ⟨a,ha,eq⟩ := has g
  let k := T.mul (T.inv a) g
  have fixed : push T k (gate T X) = gate T X := by
    unfold k
    rw [compose,← eq,pullback]
  refine ⟨k,fixed,?_⟩
  intro w hw
  constructor
  · rintro ⟨m,hm,rfl⟩
    by_cases small : Small T m
    · rw [← fixed]
      exact ⟨_,⟨hm,small⟩,rfl⟩
    apply False.elim
    apply hg m (List.mem_filter.mpr ⟨hs _ hm,decide_eq_true small⟩)
    exact List.mem_flatMap.mpr ⟨a,ha,List.mem_map.mpr ⟨_,hw,by unfold k; rw [T.comp,restore]⟩⟩
  · intro h
    rw [← fixed] at h
    obtain ⟨m,hm,e⟩ := h
    exact ⟨m,hm.1,e⟩

/-- Pairwise consistency is preserved by the gate. -/
theorem coherent (T : Moves R W) {X : W → Prop} (fin : FiniteSet X)
    (test : W → W → Prop → Prop → Prop)
    (h : ∀ a u v, test u v (push T a X u) (push T a X v)) (u v : W) :
    test u v (gate T X u) (gate T X v) := by
  obtain ⟨a,_,ha⟩ := approximate T fin [u,v]
  rw [← propext (ha u (by simp)),← propext (ha v (by simp))]
  exact h a u v

end Orientation
end Kropholler
