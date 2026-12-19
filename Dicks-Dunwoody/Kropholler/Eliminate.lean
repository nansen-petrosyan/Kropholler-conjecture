import Kropholler.Orientation
namespace Kropholler.Orientation

variable {W : Type v} {I : Type w} {R : Type u} {H : Type u'}
abbrev Test (W : Type v) := W → W → Prop → Prop → Prop
def Vertex (test : Test W) (X : W → Prop) :=
  FiniteSet X ∧ ∀ u v, test u v (X u) (X v)

structure Family (W : Type v) (I : Type w) where
  test : Test W
  atV : (W → Prop) → I → Prop
  localAt : ∀ X i, atV X i → ∃ u v, ∀ Y : W → Prop, (Y u ↔ X u) →
    (Y v ↔ X v) → atV Y i

namespace Family
variable {C : Family W I} {T : Moves R W} {X : W → Prop}

/-- An action fixing the origin, preserving vertices and permuting corners. -/
structure Preserves (C : Family W I) (T : Moves R W) : Prop where
  vertices : ∀ a X, Vertex C.test X → Vertex C.test (push T a X)
  corners : ∀ a, ∃ f : I → I, (∀ i j, f i = f j → i = j) ∧
    ∀ X i, C.atV (push T a X) i → C.atV X (f i)

theorem Preserves.bound (pr : C.Preserves T) {n : Nat} (h : Bound (C.atV X) n)
    (a : R) : Bound (C.atV (push T a X)) n := by
  obtain ⟨f,inj,k⟩ := pr.corners a
  intro l nd hl
  have dup : (l.map f).Nodup := by
    apply List.pairwise_map.mpr
    exact List.Pairwise.imp (fun {i j} ne eq => ne (inj i j eq)) nd
  have sz := h _ dup (by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hj
    exact k _ i (hl i hi))
  simpa using sz

theorem Preserves.vertex (pr : C.Preserves T) (h : Vertex C.test X) :
    Vertex C.test (gate T X) :=
  ⟨(gate_finite T h.1).1, coherent T h.1 C.test (fun a => (pr.vertices a X h).2)⟩

theorem matchCorners (h : Vertex C.test X) (T : Moves R W) (l : List I)
    (hl : ∀ i ∈ l, C.atV (gate T X) i) :
    ∃ a, ∀ i ∈ l, C.atV (push T a X) i := by
  classical
  have pick : ∀ i, ∃ s : List W, i ∈ l → ∀ Y : W → Prop,
      (∀ w ∈ s, Y w ↔ gate T X w) → C.atV Y i := by
    intro i
    by_cases hi : i ∈ l
    · obtain ⟨u,v,loc⟩ := C.localAt _ _ (hl i hi)
      exact ⟨[u,v],fun _ Y k => loc _ (k u (by simp)) (k v (by simp))⟩
    · exact ⟨[],fun he => (hi he).elim⟩
  obtain ⟨a,_,k⟩ := approximate T h.1 (l.flatMap fun i => (pick i).choose)
  exact ⟨a,fun i hi => (pick i).choose_spec hi _ (fun w hw =>
    k w (List.mem_flatMap.mpr ⟨_,hi,hw⟩))⟩

theorem gate_bound (pr : C.Preserves T) (h : Vertex C.test X) {n : Nat}
    (small : Bound (C.atV X) n) : Bound (C.atV (gate T X)) n := by
  intro l nd hl
  obtain ⟨a,ha⟩ := matchCorners h T l hl
  exact pr.bound small a l nd ha

/-- A normalised forbidden corner forces a flip at a wall of infinite orbit.
All translates of this corner by the chosen subgroup are still forbidden. -/
def Marked (C : Family W I) (T : Moves R W) (X : W → Prop) : Prop :=
  ∃ (i : I) (w : W), C.atV X i ∧ ¬ Small T w ∧
    (∀ Y, C.atV Y i → Y w) ∧
    ∀ a, ∃ j, ∀ Y, C.atV (push T a Y) j ↔ C.atV Y i

theorem decrease (pr : C.Preserves T) (h : Vertex C.test X) {n : Nat}
    (small : Bound (C.atV X) n) (mark : C.Marked T X) :
    ∃ m, m < n ∧ Bound (C.atV (gate T X)) m := by
  obtain ⟨l,nd,all⟩ := max_sample (gate_bound pr h small)
  obtain ⟨a,ha⟩ := matchCorners h T l (fun i => (all i).mp)
  obtain ⟨i,w,hit,inf,flip,trans⟩ := mark
  obtain ⟨j,hj⟩ := trans a
  have miss : j ∉ l := by
    intro mem
    have inner := (all j).mp mem
    have e : push T a (push T (T.inv a) (gate T X)) = gate T X := by
      funext z; apply propext
      constructor
      · rintro ⟨_,⟨m,hm,rfl⟩,rfl⟩; rwa [restore]
      · intro hz; exact ⟨_,⟨_,hz,rfl⟩,restore _ _ _⟩
    rw [← e] at inner
    have move := flip _ ((hj _).mp inner)
    rw [push_at] at move
    exact inf ((small_move T _ w).mp move.2)
  have sz := pr.bound small a (j :: l) (List.nodup_cons.mpr ⟨miss,nd⟩) (by
    intro k hk
    rcases List.mem_cons.mp hk with rfl | hk
    · exact (hj X).mpr hit
    · exact ha k hk)
  exact ⟨l.length,sz,bound_of_cover _ l (fun k => (all k).mpr)⟩

theorem avoid (C : Family W I) (T : Moves R W) (U : Moves H W)
    (pr : C.Preserves T) (pu : C.Preserves U)
    (origin : Vertex C.test (fun _ => False))
    (finite : FiniteSet (C.atV (fun _ => False)))
    (normalize : ∀ X n, Vertex C.test X → Bound (C.atV X) n →
      (∃ i, C.atV X i) → ∃ Y, Vertex C.test Y ∧ Bound (C.atV Y) n ∧ C.Marked T Y) :
    ∃ Y, Vertex C.test Y ∧ (∀ i, ¬ C.atV Y i) ∧ FiniteOrbit U Y := by
  obtain ⟨l,hl⟩ := finite
  obtain ⟨n,⟨X,hx,b⟩,lo⟩ := least (p := fun k =>
    ∃ X, Vertex C.test X ∧ Bound (C.atV X) k)
    ⟨l.length,_,origin,bound_of_cover _ _ hl⟩
  have clear : ∀ i, ¬ C.atV X i := by
    intro i hi
    obtain ⟨Y,hy,by',mark⟩ := normalize X n hx b ⟨i,hi⟩
    obtain ⟨m,lt,bm⟩ := decrease pr hy by' mark
    exact Nat.not_le_of_gt lt (lo m ⟨_,pr.vertex hy,bm⟩)
  refine ⟨_,pu.vertex hx,?_,(gate_finite U hx.1).2⟩
  intro i hi
  obtain ⟨a,ha⟩ := matchCorners hx U [i] (by simpa using hi)
  obtain ⟨f,_,k⟩ := pu.corners a
  exact clear _ (k X i (ha i (by simp)))

end Family
end Kropholler.Orientation
