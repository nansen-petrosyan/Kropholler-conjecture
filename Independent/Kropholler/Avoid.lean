import Kropholler.Neumann

namespace Kropholler

variable {V : Type u} {W : Type v} {I : Type w}

/-- A vertex belongs to a corner if it makes two prescribed choices.
Locality suffices, so there is no uniqueness requirement on presentations. -/
structure Corners (V : Type u) (W : Type v) (I : Type w) where
  inside : I → V → Prop
  separates : W → V → V → Prop
  localAt : ∀ i y, inside i y → ∃ ws : List W,
    ∀ z, (∀ w ∈ ws, ¬ separates w z y) → inside i z

namespace Corners
variable (C : Corners V W I)
def through (x : V) (i : I) := C.inside i x

/-- Data at a gate y. The transformations are those of the subgroup fixing y.
Only forward transport of the separating walls is needed. -/
structure AtGate (x y : V) (R : Type w) where
  perm : Moves R W
  move : R → V → V
  walls : List W
  infiniteOrbit : ∀ w ∈ walls, perm.Escapes w
  transport : ∀ a k, C.separates k (move a x) y →
    ∃ m ∈ walls, perm.act a m = k
  invariant : ∀ a n, Bound (C.through x) n → Bound (C.through (move a x)) n

variable {C} {x y : V} {R : Type w}

/-- The simultaneous avoidance step in Lemma 3.3(3). -/
theorem AtGate.approx (p : C.AtGate x y R) (ws : List W) :
    ∃ a, ∀ k ∈ ws, ¬ C.separates k (p.move a x) y := by
  obtain ⟨a,ha⟩ := p.perm.avoid p.walls p.infiniteOrbit ws
  refine ⟨a,?_⟩
  intro k hk sep
  obtain ⟨m,hm,rfl⟩ := p.transport a k sep
  exact ha m hm hk

theorem AtGate.simultaneous (p : C.AtGate x y R) (l : List I)
    (hl : ∀ i ∈ l, C.through y i) :
    ∃ a, ∀ i ∈ l, C.through (p.move a x) i := by
  classical
  have aux : ∀ i, ∃ ws : List W, i ∈ l →
      ∀ z, (∀ k ∈ ws, ¬ C.separates k z y) → C.through z i := by
    intro i
    by_cases hi : i ∈ l
    · obtain ⟨ws,h⟩ := C.localAt i y (hl i hi)
      exact ⟨ws,fun _ => h⟩
    · exact ⟨[],fun h => (hi h).elim⟩
  obtain ⟨a,ha⟩ := p.approx (l.flatMap fun i => (aux i).choose)
  exact ⟨a,fun i hi => (aux i).choose_spec hi _ (fun k hk =>
    ha k (List.mem_flatMap.mpr ⟨_,hi,hk⟩))⟩

theorem AtGate.weak (p : C.AtGate x y R) {n : Nat} (h : Bound (C.through x) n) :
    Bound (C.through y) n := by
  intro l nd hl
  obtain ⟨a,ha⟩ := p.simultaneous l hl
  exact p.invariant a n h l nd ha

theorem AtGate.strict (p : C.AtGate x y R) {n : Nat} (h : Bound (C.through x) n)
    (extra : ∀ a, ∃ i, C.through (p.move a x) i ∧ ¬ C.through y i) :
    ∃ m, m < n ∧ Bound (C.through y) m := by
  obtain ⟨l,nd,hl⟩ := max_sample (p.weak h)
  obtain ⟨a,ha⟩ := p.simultaneous l (fun i => (hl i).mp)
  obtain ⟨i,hi,miss⟩ := extra a
  have fresh : i ∉ l := fun mem => miss ((hl i).mp mem)
  have small := p.invariant a n h (i::l) (List.nodup_cons.mpr ⟨fresh,nd⟩) (by
    intro j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · exact hi
    · exact ha j hj)
  exact ⟨l.length,small,bound_of_cover _ l (fun j => (hl j).mpr)⟩

def Clear (C : Corners V W I) (x : V) := ∀ i, ¬ C.through x i

/-- Proposition 3.9, counting and minimisation. The selection hypothesis allows
a change of representative before choosing the gate. Target describes the
vertices having finite H-orbit. -/
theorem eliminate (C : Corners V W I) (Target : V → Prop)
    (start : ∃ o n, Bound (C.through o) n)
    (selectGate : ∀ x n, Bound (C.through x) n → (∃ i, C.through x i) →
      ∃ x' y, Bound (C.through x') n ∧ ∃ p : C.AtGate x' y R,
        ∀ a, ∃ i, C.through (p.move a x') i ∧ ¬ C.through y i)
    (finish : ∀ x, ∃ y, Target y ∧ Nonempty (C.AtGate x y R)) :
    ∃ y, C.Clear y ∧ Target y := by
  classical
  obtain ⟨o,n,h⟩ := start
  obtain ⟨k,⟨x,hx⟩,minim⟩ := least (p := fun m => ∃ x, Bound (C.through x) m)
    ⟨n,o,h⟩
  have clear : C.Clear x := by
    intro i hi
    obtain ⟨x',y,h',p,extra⟩ := selectGate x k hx ⟨i,hi⟩
    obtain ⟨m,lt,hm⟩ := p.strict h' extra
    exact Nat.not_le_of_gt lt (minim m ⟨y,hm⟩)
  obtain ⟨y,hy,⟨p⟩⟩ := finish x
  have zero : Bound (C.through x) 0 := by
    apply bound_of_cover _ []
    exact fun i hi => (clear i hi).elim
  refine ⟨y,?_,hy⟩
  intro i hi
  have bad := p.weak zero [i] (by simp) (by simpa using hi)
  simp at bad

end Corners
end Kropholler
