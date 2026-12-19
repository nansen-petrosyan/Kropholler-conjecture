import Kropholler.Seeds

namespace Kropholler.Seed
open Grp Orientation
variable {G : Type u} [Grp G] {B D E : G → Prop} {P H : Sub G}
local postfix:max "⁻" => Grp.inverse

def family (cs : List (Seed P B)) : Family (G → Prop) (PairW G) where
  test := wallTest B
  atV X i := Forbidden cs i ∧ chosen X i.1 ∧ chosen X i.2
  localAt X i h := by
    refine ⟨i.1,i.2,?_⟩
    intro Y u v
    exact ⟨h.1,by rw [chosen,propext u]; exact h.2.1,by rw [chosen,propext v]; exact h.2.2⟩

theorem finite_start (cs : List (Seed P B)) :
    FiniteSet ((family cs).atV (fun _ => False)) := by
  obtain ⟨l,hl⟩ := combine cs
    (fun c i => (∃ a, i = movePair a c.pair) ∧ i.1 1 ∧ i.2 1) (fun c _ => c.through)
  refine ⟨l,?_⟩
  rintro i ⟨⟨c,hc,a,e⟩,hx,hy⟩
  exact hl _ ⟨c,hc,⟨_,e⟩,by simpa [chosen] using hx,by simpa [chosen] using hy⟩

theorem pull_corner {cs : List (Seed P B)} (a : G) (X : (G → Prop) → Prop)
    (i : PairW G) :
    (family cs).atV (moveV B a X) i ↔ (family cs).atV X (movePair a⁻ i) := by
  constructor
  · rintro ⟨h,u,v⟩
    exact ⟨translated h _,(move_chosen a (sides h).1).mp u,(move_chosen a (sides h).2).mp v⟩
  · rintro ⟨h,u,v⟩
    have f : Forbidden cs i := by simpa using translated h a
    exact ⟨f,(move_chosen a (sides f).1).mpr u,(move_chosen a (sides f).2).mpr v⟩

theorem inj_move (a : G) (i j : PairW G) (e : movePair a i = movePair a j) : i = j := by
  simpa using congrArg (movePair a⁻) e

theorem transport_bound {cs : List (Seed P B)} {X : (G → Prop) → Prop}
    {n : Nat} (h : Bound ((family cs).atV X) n) (a : G) :
    Bound ((family cs).atV (moveV B a X)) n := by
  intro l nd hl
  have dup : (l.map (movePair a⁻)).Nodup :=
    List.pairwise_map.mpr (List.Pairwise.imp (fun {i j} ne eq => ne (inj_move _ i j eq)) nd)
  have sz := h _ dup (by
    intro j hj; obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hj
    exact (pull_corner _ _ _).mp (hl i hi))
  simpa using sz

theorem push_chosen (ri : rightInv H B) (a : {x // x ∈ H})
    (X : (G → Prop) → Prop) (h : WallSide B D) :
    chosen (push (leftMoves H) a X) D ↔ chosen X (tr a.val⁻ D) := by
  have e : tr a.val⁻ D 1 ↔ D 1 := by simpa [tr] using baseAgree h ri a.property
  unfold chosen
  rw [push_at,propext e]
  rfl

theorem push_corner (cs : List (Seed P B)) (ri : rightInv H B)
    (a : {x // x ∈ H}) (X : (G → Prop) → Prop) (i : PairW G) :
    (family cs).atV (push (leftMoves H) a X) i ↔
    (family cs).atV X (movePair a.val⁻ i) := by
  constructor
  · rintro ⟨h,u,v⟩
    exact ⟨translated h _,(push_chosen ri a X (sides h).1).mp u,
      (push_chosen ri a X (sides h).2).mp v⟩
  · rintro ⟨h,u,v⟩
    have f : Forbidden cs i := by simpa using translated h a.val
    exact ⟨f,(push_chosen ri a X (sides f).1).mpr u,(push_chosen ri a X (sides f).2).mpr v⟩

theorem preserves (cs : List (Seed P B)) (le : leftInv P B) (ai : almost P B)
    (ri : rightInv H B) : (family cs).Preserves (leftMoves H) := by
  constructor
  · intro a X h
    rw [push_eq_move ri a h]
    exact move_vertex le ai a.val h
  · exact fun a => ⟨_,inj_move a.val⁻,fun X i => (push_corner cs ri a X i).mp⟩

def Clear (cs : List (Seed P B)) (X : (G → Prop) → Prop) :=
  Vertex (wallTest B) X ∧ ∀ i, ¬ (family cs).atV X i

theorem clear_move {cs : List (Seed P B)} (le : leftInv P B) (ai : almost P B)
    (a : G) {X : (G → Prop) → Prop} (h : Clear cs X) : Clear cs (moveV B a X) :=
  ⟨move_vertex le ai a h.1,fun i k => h.2 _ ((pull_corner a X i).mp k)⟩

/-- Proposition 3.9 for an arbitrary finite list of normalised seed corners. -/
theorem eliminate (cs : List (Seed P B)) (le : leftInv P B) (ai : almost P B)
    (ri : rightInv H B) (rp : rightInv P B) :
    ∃ X, Clear cs X ∧ FiniteOrbit (leftMoves H) X := by
  suffices ∃ X, Vertex (family cs).test X ∧ (∀ i, ¬ (family cs).atV X i) ∧
      FiniteOrbit (leftMoves H) X by
    obtain ⟨X,h,k,o⟩ := this
    exact ⟨X,⟨h,k⟩,o⟩
  apply Family.avoid _ _ _ (preserves cs le ai rp) (preserves cs le ai ri)
    (origin_vertex B) (finite_start cs)
  rintro X n hx bound ⟨i,h⟩
  obtain ⟨c,hc,t,eq⟩ := h.1
  subst i
  have hit : (family cs).atV (moveV B t⁻ X) c.pair := by
    rw [pull_corner,inv_inv]; exact h
  refine ⟨_,move_vertex le ai t⁻ hx,transport_bound bound t⁻,c.pair,c.E,hit,c.inf,?_,?_⟩
  · intro Y k
    have u : chosen Y c.E := k.2.2
    simpa [chosen,c.away] using u
  · intro a
    refine ⟨movePair a.val c.pair,?_⟩
    intro Y
    rw [push_corner cs rp,undoPair]

end Kropholler.Seed
