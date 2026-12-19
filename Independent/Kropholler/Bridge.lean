import Kropholler.Centre
namespace Kropholler
open Grp Orientation Cuts Walls
local postfix:max "⁻" => Grp.inverse
variable {G : Type u} [Grp G] {V : Type v} {P Q H : Sub G}

/-- The graph consists of the directed translates of (x,y).
Connectivity is tested by cuts. The bridge condition implies both
absence of inversions and acyclicity, by translation. -/
structure OneEdge (T : Act G V) (x y : V) (H : Sub G) : Prop where
  connected : ∀ C : Cut V, (∀ g, C (T.go g x) = C (T.go g y)) → ∀ u v, C u = C v
  bridge : ∃ C : Cut V, C x ∧ ¬ C y ∧ ∀ g, C (T.go g x) ≠ C (T.go g y) →
    T.go g x = x ∧ T.go g y = y
  moving : ∀ u, (∀ g, T.go g u = u) → False
  elliptic : ∃ u, ∀ g, g ∈ H → T.go g u = u

namespace NestedData
variable (d : NestedData G V P H)
abbrev R := d.sys.act
abbrev X := d.sys.walls.Node
def across (D : Cut V) (x y : d.X) := d.sys.walls.link x y ∧ x.take D ∧ ¬ y.take D
theorem edge : ∃ x y, d.across d.A x y := by
  obtain ⟨a,u⟩ := d.sys.non.1
  obtain ⟨b,v⟩ := d.sys.non.2
  obtain ⟨⟨x,y⟩,l,k⟩ := connected a (d.sys.walls.half d.A)
    ⟨_,show (d.sys.walls.point a).take d.A from ⟨d.sys.base,u⟩⟩
    ⟨d.sys.walls.point b,fun h => v h.2⟩
  change x.take d.A ≠ y.take d.A at k
  by_cases h : x.take d.A
  · exact ⟨x,y,l,h,fun p => k (propext (iff_of_true h p))⟩
  · exact ⟨y,x,link_sym l,by grind,h⟩

variable {d} {x y z w : d.X} {D E : Cut V}
theorem across.bdary (h : d.across D x y) :
    bd d.sys.walls.link (d.sys.walls.half D) (x,y) :=
  ⟨h.1,fun e => h.2.2 (Eq.mp e h.2.1)⟩
theorem across.move (h : d.across D x y) (g : G) :
    d.across (d.T.sets.go g D) (d.R.go g x) (d.R.go g y) := by
  refine ⟨move_link d.sys.stable g h.1,?_⟩
  change x.take (d.T.sets.go g⁻ (d.T.sets.go g D)) ∧ ¬ y.take (d.T.sets.go g⁻ (d.T.sets.go g D))
  rw [Act.undo] <;> exact h.2
theorem across.rev (h : d.across D x y) : d.across (compl D) y x :=
  ⟨link_sym h.1,(y.opposite _ (x.valid _ h.2.1)).mpr h.2.2,
    fun t => (x.opposite _ (x.valid _ h.2.1)).mp t h.2.1⟩
theorem across.unique (h : d.across D x y) (k : d.across D z w) : x = z ∧ y = w := by
  have aux : ∀ {D : Cut V} {x y z w : d.X}, d.across D x y → d.across D z w → x = z := by
    intro A a b c e p q
    apply Walls.ext; intro B
    apply Classical.byContradiction; intro ne
    rcases parallel p.bdary q.bdary ne with (rfl|rfl)|l
    · exact ne (propext (iff_of_true p.2.1 q.2.1))
    · exact ne (propext (iff_of_false p.rev.2.2 q.rev.2.2))
    · exact d.nest _ _ (a.valid _ p.2.1) (valid_diff ne) l
  exact ⟨aux h k,aux h.rev k.rev⟩
theorem across.label (h : d.across D x y) (k : d.across E x y) : E = D := by
  rcases link_flip h.1 h.bdary.2 k.bdary.2 with e|rfl
  · exact e
  · exact (h.rev.2.2 k.2.1).elim

theorem across.orbit (h : d.across d.A x y) (l : d.sys.walls.link z w) :
    ∃ g, (d.R.go g x = z ∧ d.R.go g y = w) ∨ (d.R.go g x = w ∧ d.R.go g y = z) := by
  obtain ⟨g,k⟩ := d.sys.locate (e := (z,w)) l
  have ne : z.take (d.T.sets.go g d.A) ≠ w.take (d.T.sets.go g d.A) := k.2
  refine ⟨g,?_⟩
  by_cases p : z.take (d.T.sets.go g d.A)
  · exact .inl ((h.move g).unique ⟨l,p,by grind⟩)
  · exact .inr ((h.move g).unique ⟨link_sym l,by grind,p⟩)
theorem across.conn (h : d.across d.A x y) (C : Cut d.X)
    (eq : ∀ g, C (d.R.go g x) = C (d.R.go g y)) (u v : d.X) : C u = C v := by
  have aux : ∀ a b, C a → ¬ C b → False := by
    intro a b p q
    obtain ⟨⟨z,w⟩,l,k⟩ := connected (d.o 1) C ⟨a,p⟩ ⟨b,q⟩
    obtain ⟨g,(r|r)⟩ := h.orbit l
    · exact k (by simpa [r.1,r.2] using eq g)
    · exact k (by simpa [r.1,r.2] using (eq g).symm)
  exact propext ⟨fun p => Classical.byContradiction (aux u v p),fun p => Classical.byContradiction (aux v u p)⟩

theorem across.stab (h : d.across d.A x y) :
    d.R.pairs.stab (x,y) = d.T.sets.stab d.A := by
  apply sub_ext; intro g
  change (d.R.go g x,d.R.go g y) = (x,y) ↔ d.T.sets.go g d.A = d.A
  rw [Prod.mk.injEq]
  constructor
  · rintro ⟨p,q⟩
    exact h.label (by simpa only [p,q] using h.move g)
  · intro k
    exact across.unique (by have z := h.move g; rw [k] at z; exact z) h

theorem across.flip (h : d.across d.A x y) (g : G) :
    d.T.sets.go g d.A = compl d.A ↔ d.R.go g x = y ∧ d.R.go g y = x := by
  constructor
  · intro k
    exact across.unique (by rw [← k]; exact h.move g) h.rev
  · rintro ⟨p,q⟩
    exact h.rev.label (by simpa only [p,q] using h.move g)

theorem across.centre (h : d.across d.A x y) :
    (∃ u, ∀ g, g ∈ H → d.R.go g u = u) ∨
    ((∃ a, d.R.go a x = y ∧ d.R.go a y = x) ∧
    ∃ b, ∀ g, g ∈ H →
      (d.R.go g (d.R.go b x) = d.R.go b x ∧ d.R.go g (d.R.go b y) = d.R.go b y) ∨
      (d.R.go g (d.R.go b x) = d.R.go b y ∧ d.R.go g (d.R.go b y) = d.R.go b x)) := by
  classical
  by_cases ex : ∃ D, d.disputed D ∧ d.score D = d.score (compl D) ∧ d.reverses D
  · right
    obtain ⟨D,p,k,a,ha,e⟩ := ex
    obtain ⟨b,hb⟩ := p.1
    have aux : ∀ g, g ∈ H → same (d.T.sets.go b d.A) (d.T.sets.go (g*b) d.A) := by
      intro g hg
      have q := d.unique_tie p
        (D := D) (E := d.T.sets.go g D)
        ⟨d.sys.stable _ _ p.1,d.hit_move hg p.2.1,d.hit_move hg p.2.2⟩ k
        (by rw [← Act.co,d.score_move hg,d.score_move hg,k])
      rw [Act.mul]
      rcases hb with rfl|rfl
      · exact q
      · unfold same at q
        rw [Act.co,cc] at q
        rcases q with q|q
        · exact .inl (by simpa using congrArg compl q)
        · exact .inr (by simpa using congrArg compl q)
    constructor
    · refine ⟨b⁻*(a*b),(h.flip _).mp ?_⟩
      rw [Act.mul,Act.mul]
      rcases hb with rfl|rfl
      · rw [e,Act.co,Act.undo]
      · rw [Act.co,cc] at e
        have t := congrArg compl e
        rw [cc] at t
        rw [t,Act.co,Act.undo]
    refine ⟨b,?_⟩
    intro g hg
    rw [← Act.mul,← Act.mul]
    have z := h.move (g*b)
    rcases aux g hg with r|r
    · rw [r] at z; exact .inl (z.unique (h.move b))
    · rw [r] at z; exact .inr (z.unique (h.move b).rev)
  exact .inl (d.centre fun D p k r => ex ⟨D,p,k,r⟩)
end NestedData
end Kropholler
