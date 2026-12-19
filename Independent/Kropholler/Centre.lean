import Kropholler.Select
namespace Kropholler
open Grp Orientation Cuts Walls
local postfix:max "⁻" => Grp.inverse
variable {G : Type u} [Grp G] {V : Type v} {P Q H : Sub G}

namespace NestedData
variable (d : NestedData G V P H)
def hits (D : Cut V) := ∃ h, h ∈ H ∧ D (d.o h)
def disputed (D : Cut V) := d.sys.walls.has D ∧ d.hits D ∧ d.hits (compl D)
theorem disputed_fin : FiniteSet d.disputed := by
  apply fin_sub (fin_bi d.fin (fun x D => d.sys.walls.has D ∧ D x ≠ D (d.o 1))
    (fun x _ => d.sys.fin x _))
  rintro D ⟨v,⟨a,p,k⟩,b,q,l⟩
  by_cases t : D (d.o 1)
  · exact ⟨_,⟨b,q,rfl⟩,v,fun e => l (e.symm ▸ t)⟩
  · exact ⟨_,⟨a,p,rfl⟩,v,fun e => t (e ▸ k)⟩
theorem disputed_co {D : Cut V} (h : d.disputed D) : d.disputed (compl D) :=
  ⟨d.sys.walls.co _ h.1,h.2.2,by rw [cc]; exact h.2.1⟩
theorem hit_move {g : G} (hg : g ∈ H) {D : Cut V} (h : d.hits D) :
    d.hits (d.T.sets.go g D) := by
  obtain ⟨a,p,k⟩ := h
  exact ⟨g*a,H.prod hg p,by rwa [d.eq,Act.eval]⟩
theorem hit_iff {g : G} (hg : g ∈ H) (D : Cut V) :
    d.hits (d.T.sets.go g D) ↔ d.hits D :=
  ⟨fun k => by simpa using d.hit_move (H.rev hg) k,d.hit_move hg⟩
def above (D E : Cut V) := d.disputed E ∧ ∀ x, D x → E x
noncomputable def score (D : Cut V) := cardS (d.above D)
theorem above_fin (D : Cut V) : FiniteSet (d.above D) :=
  fin_sub d.disputed_fin fun _ h => h.1
theorem score_le {g : G} (hg : g ∈ H) (D : Cut V) :
    d.score D ≤ d.score (d.T.sets.go g D) := by
  apply card_inj (d.above_fin _) (d.T.sets.go g) _ (d.T.sets.inj g)
  rintro E ⟨⟨v,h,k⟩,sub⟩
  exact ⟨⟨d.sys.stable _ _ v,d.hit_move hg h,d.hit_move hg k⟩,fun x => sub (d.T.go g⁻ x)⟩
theorem score_move {g : G} (hg : g ∈ H) (D : Cut V) :
    d.score (d.T.sets.go g D) = d.score D :=
  Nat.le_antisymm (by simpa using d.score_le (H.rev hg) (d.T.sets.go g D)) (d.score_le hg D)

theorem overlap {D E : Cut V} (p : d.disputed D) (q : d.disputed E)
    (a : d.score D ≤ d.score (compl D)) (b : d.score E ≤ d.score (compl E))
    (ne : E ≠ compl D) : ∃ x, D x ∧ E x := by
  apply Classical.byContradiction; intro bad
  have sub : ∀ x, D x → compl E x := fun x u v => bad ⟨x,u,v⟩
  have strict : d.score (compl E) < d.score D := by
    apply card_lt (d.above_fin D) (fun F h => ⟨h.1,fun x hx => h.2 x (sub x hx)⟩)
      (x := D) ⟨p,fun _ t => t⟩
    intro t
    apply ne; funext x; apply propext
    exact ⟨fun v u => sub x u v,fun u => Classical.byContradiction fun v => u (t.2 x v)⟩
  have weak : d.score (compl D) ≤ d.score E := by
    apply card_mono (d.above_fin E)
    exact fun F h => ⟨h.1,fun x hx => h.2 x (fun u => sub x u hx)⟩
  omega

theorem unique_tie {D E : Cut V} (p : d.disputed D) (q : d.disputed E)
    (a : d.score D = d.score (compl D)) (b : d.score E = d.score (compl E)) :
    same D E := by
  apply Classical.byContradiction
  intro ne
  have m : d.score (compl D) ≤ d.score (compl (compl D)) := by simp [cc,a]
  have n : d.score (compl E) ≤ d.score (compl (compl E)) := by simp [cc,b]
  obtain ⟨x,hx,kx⟩ := d.overlap p q (Nat.le_of_eq a) (Nat.le_of_eq b) (fun h => ne (.inr h))
  obtain ⟨y,hy,ky⟩ := d.overlap p (d.disputed_co q) (Nat.le_of_eq a) n
    (fun h => ne (.inl (by simpa using congrArg compl h)))
  obtain ⟨z,hz,kz⟩ := d.overlap (d.disputed_co p) q m (Nat.le_of_eq b)
    (by rw [cc]; exact fun h => ne (.inl h))
  obtain ⟨w,hw,kw⟩ := d.overlap (d.disputed_co p) (d.disputed_co q) m n
    (fun h => ne (.inr (by simpa using congrArg compl h)))
  exact d.nest _ _ p.1 q.1 ⟨⟨x,y,hx,hy,fun e => ky (e ▸ kx)⟩,z,w,hz,hw,fun e => kw (e ▸ kz)⟩

def reverses (D : Cut V) := ∃ g, g ∈ H ∧ d.T.sets.go g D = compl D
theorem centre (no : ∀ D, d.disputed D → d.score D = d.score (compl D) → ¬ d.reverses D) :
    ∃ X, ∀ h, h ∈ H → d.sys.act.go h X = X := by
  classical
  let tie := fun D => d.disputed D ∧ d.score D = d.score (compl D)
  have tieRule : ∃ t : Cut (Cut V), (∀ D, tie D → (t (compl D) ↔ ¬ t D)) ∧
      ∀ g, g ∈ H → ∀ D, t (d.T.sets.go g D) ↔ t D := by
    by_cases ex : ∃ D, tie D
    · obtain ⟨D,p,a⟩ := ex
      let t := fun E => ∃ g, g ∈ H ∧ d.T.sets.go g D = E
      have u : t D := ⟨1,H.id,d.T.sets.id D⟩
      have v : ¬ t (compl D) := no D p a
      refine ⟨t,?_,?_⟩
      · rintro E ⟨q,b⟩
        rcases d.unique_tie p q a b with rfl|rfl <;> simp [u,v]
      intro g hg E
      constructor
      · rintro ⟨a,ha,h⟩
        exact ⟨_,H.prod (H.rev hg) ha,by rw [Act.mul,h,Act.undo]⟩
      · rintro ⟨a,ha,rfl⟩
        exact ⟨_,H.prod hg ha,Act.mul _ _ _ _⟩
    exact ⟨fun _ => False,fun D h => (ex ⟨D,h⟩).elim,fun _ _ _ => Iff.rfl⟩
  obtain ⟨t,tc,tm⟩ := tieRule
  let pick := fun D => d.sys.walls.has D ∧ d.hits D ∧
    (d.hits (compl D) → d.score D < d.score (compl D) ∨ (d.score D = d.score (compl D) ∧ t D))
  have opp : ∀ D, d.sys.walls.has D → (pick (compl D) ↔ ¬ pick D) := by
    intro D v
    have ex : d.hits D ∨ d.hits (compl D) := by
      by_cases h : D (d.o 1)
      · exact .inl ⟨1,H.id,h⟩
      · exact .inr ⟨1,H.id,h⟩
    simp only [pick,cc,v,d.sys.walls.co D v,true_and]
    have k : d.hits D → d.hits (compl D) → d.score D = d.score (compl D) →
        (t (compl D) ↔ ¬ t D) := fun p q a => tc _ ⟨⟨v,p,q⟩,a⟩
    grind
  have meet : ∀ D E, pick D → pick E → ∃ x, D x ∧ E x := by
    rintro D E ⟨v,p,a⟩ ⟨w,q,b⟩
    apply Classical.byContradiction
    intro bad
    obtain ⟨g,hg,k⟩ := id p
    obtain ⟨h,hh,l⟩ := id q
    have u : d.hits (compl D) := ⟨h,hh,fun i => bad ⟨_,i,l⟩⟩
    have z : d.hits (compl E) := ⟨g,hg,fun i => bad ⟨_,k,i⟩⟩
    apply bad
    apply d.overlap ⟨v,p,u⟩ ⟨w,q,z⟩ (by specialize a u; omega) (by specialize b z; omega)
    rintro rfl
    exact (opp D v).mp ⟨w,q,b⟩ ⟨v,p,a⟩
  have f : ∀ x, FiniteSet (fun D => d.sys.walls.has D ∧ pick D ≠ D x) := by
    intro x
    apply fin_sub (fin_add d.disputed_fin (d.sys.fin (d.o 1) x))
    rintro D ⟨v,k⟩
    by_cases eq : D (d.o 1) = D x
    · left
      by_cases z : D x
      · have p : d.hits D := ⟨1,H.id,eq.symm ▸ z⟩
        exact ⟨v,p,Classical.byContradiction fun bad =>
          k (propext (iff_of_true ⟨v,p,fun h => (bad h).elim⟩ z))⟩
      · have p : pick D := by grind
        exact ⟨v,p.2.1,1,H.id,fun h => z (eq ▸ h)⟩
    exact .inr ⟨v,eq⟩
  refine ⟨⟨pick,fun _ h => h.1,opp,meet,f⟩,?_⟩
  intro h hh
  apply Walls.ext
  intro D
  have u : d.sys.walls.has (d.T.sets.go h⁻ D) ↔ d.sys.walls.has D :=
    ⟨fun k => by simpa using d.sys.stable h _ k,d.sys.stable _ _⟩
  change pick (d.T.sets.go h⁻ D) = pick D
  simp only [pick,← d.T.co,u,d.hit_iff (H.rev hh),d.score_move (H.rev hh),tm _ (H.rev hh)]
end NestedData
end Kropholler
