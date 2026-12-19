import Kropholler.Eliminate
import Kropholler.Double
namespace Kropholler
open Grp Orientation
variable {G : Type u} [Grp G] {B D E : G → Prop} {P H : Sub G}
local postfix:max "⁻" => Grp.inverse

@[simp] theorem inv_one : (1:G)⁻ = 1 := by simpa using inv_mul (1:G)
@[simp] theorem tr_one (B : G → Prop) : tr 1 B = B := by funext x; simp [tr]
theorem tr_mul (g h : G) (B : G → Prop) : tr (g*h) B = tr g (tr h B) := by
  funext x; simp [tr,assoc]
@[simp] theorem tr_undo (g : G) (B : G → Prop) : tr g⁻ (tr g B) = B := by
  rw [← tr_mul,inv_mul,tr_one]
@[simp] theorem tr_redo (g : G) (B : G → Prop) : tr g (tr g⁻ B) = B := by
  rw [← tr_mul,mul_inv,tr_one]
theorem tr_fixed (h : leftInv P B) {g : G} (hg : g ∈ P) : tr g B = B :=
  funext fun x => propext (h _ (P.rev hg) x)
theorem right_tr (h : rightInv H B) (g : G) : rightInv H (tr g B) :=
  fun x a ha => by simp [tr,← assoc,h _ _ ha]

def WallSide (B D : G → Prop) := ∃ g, side (tr g B) D
theorem WallSide.move (h : WallSide B D) (a : G) : WallSide B (tr a D) := by
  obtain ⟨g,hg⟩ := h
  refine ⟨a*g,?_⟩
  rw [tr_mul]
  rcases hg with rfl | rfl
  · exact .inl rfl
  · exact .inr rfl

theorem WallSide.right (h : WallSide B D) (ri : rightInv H B) : rightInv H D := by
  obtain ⟨g,hg⟩ := h
  exact hg.right (right_tr ri g)

theorem baseAgree (h : WallSide B D) (ri : rightInv H B) {a : G} (ha : a ∈ H) :
    D a ↔ D 1 := by simpa using h.right ri 1 a ha

theorem finite_changes (le : leftInv P B) (ai : almost P B) (a : G) :
    FiniteSet (fun D => WallSide B D ∧ ¬ (D 1 ↔ D a)) := by
  obtain ⟨l,hl⟩ := ai a
  refine ⟨l.flatMap (fun t => [tr t⁻ B,compl (tr t⁻ B)]),?_⟩
  rintro D ⟨⟨g,hg⟩,bad⟩
  have hit : delta a (tr g B) 1 := by
    rw [← hg.delta_eq]; simpa [delta] using bad
  rw [delta_tr] at hit
  obtain ⟨t,ht,k⟩ := hl _ hit
  have p : g⁻ * t⁻ ∈ P := by simpa [rc] using k
  have e : tr g B = tr t⁻ B := by
    calc
      _ = tr g (tr (g⁻ * t⁻) B) := by rw [tr_fixed le p]
      _ = _ := by rw [← tr_mul,redo]
  rw [e] at hg
  exact List.mem_flatMap.mpr ⟨_,ht,by simp [side] at hg; simpa using hg⟩

/-- The coordinates of an orientation are the sides of all walls. Coordinates
outside this family are forced to zero, so that translation is total. -/
def chosen (X : (G → Prop) → Prop) (D : G → Prop) := ¬ (X D ↔ D 1)
def wallTest (B : G → Prop) : Test (G → Prop) := fun D E u v =>
  (u → WallSide B D) ∧
  (WallSide B D → WallSide B E →
    ∃ x, (D x ↔ ¬ (u ↔ D 1)) ∧ (E x ↔ ¬ (v ↔ E 1)))

def moveV (B : G → Prop) (a : G) (X : (G → Prop) → Prop) (D : G → Prop) :=
  WallSide B D ∧ ¬ (chosen X (tr a⁻ D) ↔ D 1)

theorem move_chosen {X : (G → Prop) → Prop} (a : G) (h : WallSide B D) :
    chosen (moveV B a X) D ↔ chosen X (tr a⁻ D) := by
  simp only [chosen,moveV]
  grind

theorem origin_vertex (B : G → Prop) : Vertex (wallTest B) (fun _ => False) := by
  refine ⟨⟨[],by simp⟩,fun D E => ⟨False.elim,fun _ _ => ⟨1,?_⟩⟩⟩
  simp

theorem move_vertex (le : leftInv P B) (ai : almost P B) (a : G)
    {X : (G → Prop) → Prop} (v : Vertex (wallTest B) X) :
    Vertex (wallTest B) (moveV B a X) := by
  obtain ⟨l,hl⟩ := finite_changes le ai a
  obtain ⟨s,hs⟩ := v.1
  refine ⟨⟨l ++ s.map (tr a),?_⟩,?_⟩
  · rintro D ⟨h,k⟩
    rw [List.mem_append]
    by_cases same : D 1 ↔ D a
    · right
      apply List.mem_map.mpr
      refine ⟨_,hs (tr a⁻ D) ?_,tr_redo a D⟩
      have eq : (tr a⁻ D) 1 ↔ D 1 := by simpa [tr] using same.symm
      unfold chosen at k
      grind
    · exact .inl (hl D ⟨h,same⟩)
  · intro D E
    refine ⟨fun h => h.1,?_⟩
    intro hd he
    obtain ⟨x,hx,hy⟩ := (v.2 _ _).2 (hd.move a⁻) (he.move a⁻)
    refine ⟨a*x,?_,?_⟩
    · change D (a*x) ↔ chosen (moveV B a X) D
      rw [move_chosen a hd]
      exact (show D (a*x) ↔ tr a⁻ D x by simp [tr]).trans hx
    · change E (a*x) ↔ chosen (moveV B a X) E
      rw [move_chosen a he]
      exact (show E (a*x) ↔ tr a⁻ E x by simp [tr]).trans hy

theorem push_eq_move (ri : rightInv H B) (a : {x // x ∈ H})
    {X : (G → Prop) → Prop} (v : Vertex (wallTest B) X) :
    push (leftMoves H) a X = moveV B a.val X := by
  funext D
  apply propext
  rw [push_at]
  change X (tr a.val⁻ D) ↔ _
  by_cases h : WallSide B D
  · have eq : tr a.val⁻ D 1 ↔ D 1 := by simpa [tr] using baseAgree h ri a.property
    unfold moveV chosen; grind
  · have hn : ¬ X (tr a.val⁻ D) := by
      intro hh
      have h' := ((v.2 _ D).1 hh).move a.val
      rw [tr_redo] at h'
      contradiction
    simp [moveV,h,hn]

end Kropholler
