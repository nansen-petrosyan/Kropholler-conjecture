import Kropholler.DDTree
namespace Kropholler.V19
open Grp Orientation Cuts Walls Seed
local postfix:max "⁻" => Grp.inverse
variable {G : Type u} [Grp G] {V : Type v} {P H : Sub G}

variable {B : Cut G} {cs : List (Seed P B)}
abbrev U (cs : List (Seed P B)) := {X // Clear cs X}
def restrictSide (cs : List (Seed P B)) (D : Cut G) (X : U cs) := chosen X.val D
theorem baseSide (B : Cut G) : WallSide B B := ⟨1,Or.inl (tr_one _).symm⟩
theorem restrictCo {D : Cut G} (m : WallSide B D) :
    restrictSide cs (compl D) = compl (restrictSide cs D) := by
  funext X; exact propext (chosen_compl X.property.1 m)

theorem clearExt (X Y : U cs) (eq : ∀ D, WallSide B D → (chosen X.val D ↔ chosen Y.val D)) :
    X = Y := by
  apply Subtype.ext; funext D
  by_cases k : WallSide B D
  · have z := eq D k; unfold chosen at z; grind
  have a := (X.property.1.2 D D).1
  have b := (Y.property.1.2 D D).1
  exact propext (iff_of_false (fun h => k (a h)) (fun h => k (b h)))

variable (cs) (le : leftInv P B) (ai : almost P B)
def onU (cs : List (Seed P B)) (le : leftInv P B) (ai : almost P B) : Act G (U cs) where
  go a X := ⟨moveV B a X.val,clear_move le ai a X.property⟩
  id X := by
    apply clearExt; intro D m
    change chosen (moveV B 1 X.val) D ↔ _
    rw [move_chosen _ m,inv_one,tr_one]
  mul a b X := by
    apply clearExt; intro D m
    change chosen (moveV B (a*b) X.val) D ↔ chosen (moveV B a (moveV B b X.val)) D
    rw [move_chosen _ m,move_chosen _ m,move_chosen _ (m.move _),inv_product,tr_mul]

theorem restrictMove (a : G) :
    (onU cs le ai).sets.go a (restrictSide cs B) = restrictSide cs (tr a B) := by
  funext X
  change chosen (moveV B a⁻ X.val) B = chosen X.val (tr a B)
  rw [propext (move_chosen _ (baseSide B)),inv_inv]

theorem traceEq (X : U cs) :
    (fun g => restrictSide cs B ((onU cs le ai).go g X)) = recut X.val B := by
  funext g; exact propext (move_chosen g (baseSide B))

theorem sepU (X Y : U cs) :
    FiniteSet (fun D => restrictSide cs D X ≠ restrictSide cs D Y) := by
  apply fin_sub (fin_add X.property.1.1 Y.property.1.1)
  intro D h
  unfold restrictSide chosen at h; grind

theorem systemU (X : U cs) (pr : proper P (recut X.val B)) :
    System (onU cs le ai) (restrictSide cs B) := by
  have k := pr.nonempty
  rw [← traceEq cs le ai X] at k
  obtain ⟨⟨a,p⟩,b,q⟩ := k
  refine ⟨⟨⟨_,p⟩,⟨_,q⟩⟩,?_⟩
  intro Y Z
  apply fin_sub (fin_image (sepU cs Y Z) (restrictSide cs))
  rintro _ ⟨⟨g,rfl|rfl⟩,t⟩ <;> rw [restrictMove] at t ⊢
  · exact ⟨_,t,rfl⟩
  · rw [← restrictCo (WallSide.move (baseSide B) g)] at t ⊢
    exact ⟨_,t,rfl⟩

theorem stabiliserU {S : List G} (gen : Generates S) (pr : proper P B)
    (X : U cs) (r : proper P (recut X.val B)) :
    Pre ((onU cs le ai).sets.stab (restrictSide cs B)) P := by
  apply small_pre gen ai pr
  obtain ⟨⟨a,p⟩,b,q⟩ := r.nonempty
  rw [← traceEq cs le ai X] at p q
  apply fin_sub (sepU cs ((onU cs le ai).go a X) ((onU cs le ai).go b X))
  rintro _ ⟨g,rfl⟩
  have k := (onU cs le ai).sets.mem.mp g.property
  rw [restrictMove] at k
  change restrictSide cs (tr g.val B) _ ≠ restrictSide cs (tr g.val B) _
  rw [k]
  exact fun e => q (Eq.mp e p)

theorem crossesU (fin : FiniteSet (fun E => (∃ g, E = tr g B) ∧ Full cs B E)) :
    FiniteSet (fun E => sides (onU cs le ai) (restrictSide cs B) E ∧ crosses (restrictSide cs B) E) := by
  have aux : ∀ g, crosses (restrictSide cs B) (restrictSide cs (tr g B)) → Full cs B (tr g B) := by
    intro g h D E d e
    have p : ∃ i : Prop, ∀ X : U cs, restrictSide cs B X = i → chosen X.val D := by
      rcases d with rfl|rfl
      · exact ⟨True,fun _ k => of_eq_true k⟩
      · exact ⟨False,fun X k => (chosen_compl X.property.1 (baseSide B)).mpr (of_eq_false k)⟩
    have q : ∃ j : Prop, ∀ X : U cs, restrictSide cs (tr g B) X = j → chosen X.val E := by
      rcases e with rfl|rfl
      · exact ⟨True,fun _ k => of_eq_true k⟩
      · exact ⟨False,fun X k => (chosen_compl X.property.1 ((baseSide B).move g)).mpr (of_eq_false k)⟩
    obtain ⟨i,u⟩ := p
    obtain ⟨j,v⟩ := q
    obtain ⟨X,m,n⟩ := four.mp h i j
    exact ⟨_,X.property,u X m,v X n⟩
  have k := fin_image fin (restrictSide cs)
  apply fin_sub (fin_add k (fin_image k compl))
  rintro _ ⟨⟨g,rfl|rfl⟩,h⟩ <;> rw [restrictMove] at h ⊢
  · exact .inl ⟨_,⟨⟨g,rfl⟩,aux g h⟩,rfl⟩
  · exact .inr ⟨_,⟨_,⟨⟨g,rfl⟩,aux g ((Cuts.flip' _ _).mp h)⟩,rfl⟩,rfl⟩

theorem orbitU (X : U cs) (ri : rightInv H B) (h : FiniteOrbit (leftMoves H) X.val) :
    FiniteSet (fun Y => ∃ a, a ∈ H ∧ (onU cs le ai).go a X = Y) := by
  obtain ⟨l,k⟩ := h
  refine fin_inj (t := fun Y => Y ∈ l) ⟨l,fun _ t => t⟩ Subtype.val ?_ (fun _ _ _ _ => Subtype.ext)
  rintro _ ⟨a,u,rfl⟩
  have e := k ⟨a,u⟩
  rw [push_eq_move ri _ X.property.1] at e
  exact e
end Kropholler.V19
