import Kropholler.Detection

namespace Kropholler
variable {G : Type u} [Grp G] {b : Basis G} {S : List G}

/-- A boundary with a realised maximum and a duplicate-free enumeration of
the top pairs. The generator is part of the key, as in Definition 2.6. -/
structure Profile (b : Basis G) (S : List G) (X : G → Prop) where
  exp : ∀ s, s ∈ S → Expansion b (delta s X)
  rank : Nat
  bound : ∀ s (hs : s ∈ S), ∀ d ∈ (exp s hs).terms, d.height ≤ rank
  top : List (G × Atom b)
  nd : top.Nodup
  pos : 0 < top.length
  spec : ∀ s d, (s,d) ∈ top ↔ ∃ hs : s ∈ S, d ∈ (exp s hs).terms ∧ d.height = rank

variable {X Y Z : G → Prop}

def side (A D : G → Prop) := D = A ∨ D = compl A
def corner (A B C : G → Prop) :=
  ∃ D E, side A D ∧ side B E ∧ C = inter D E

theorem edge_subset (h : corner X Y Z) (s x : G) :
    delta s Z x → delta s X x ∨ delta s Y x := by
  obtain ⟨D,E,hd,he,rfl⟩ := h
  rcases hd with rfl | rfl <;> rcases he with rfl | rfl <;>
    simp only [delta,inter,compl] <;> grind

theorem Profile.support (r : Profile b S X) (s : Profile b S Y) (t : Profile b S Z)
    (h : corner X Y Z) (g : G) (hg : g ∈ S) (p : Atom b)
    (mem : p ∈ (t.exp g hg).terms)
    (mx : r.rank ≤ p.height) (my : s.rank ≤ p.height) (mz : t.rank ≤ p.height) :
    p ∈ (r.exp g hg).terms ∨ p ∈ (s.exp g hg).terms := by
  obtain ⟨z,hx,hy,hz⟩ := detectThree (r.exp g hg) (s.exp g hg) (t.exp g hg) p
    (fun d hd => Nat.le_trans (r.bound g hg d hd) mx)
    (fun d hd => Nat.le_trans (s.bound g hg d hd) my)
    (fun d hd => Nat.le_trans (t.bound g hg d hd) mz)
  exact (edge_subset h g z (hz.mpr mem)).imp hx.mp hy.mp

/-- Lemma 2.9, first assertion. -/
theorem Profile.rank_le (r : Profile b S X) (s : Profile b S Y) (t : Profile b S Z)
    (h : corner X Y Z) : t.rank ≤ max r.rank s.rank := by
  apply Classical.byContradiction
  intro neg
  obtain ⟨⟨g,p⟩,hp⟩ := List.exists_mem_of_ne_nil t.top (by
    have hh := t.pos; intro e; rw [e] at hh; contradiction)
  obtain ⟨hg,mem,e⟩ := (t.spec g p).mp hp
  rcases r.support s t h g hg p mem (by omega) (by omega) (by omega) with a | a
  · have := r.bound g hg p a; omega
  · have := s.bound g hg p a; omega

/-- Lemma 2.9, second assertion at the common rank used by Lemma 2.10. -/
theorem Profile.top_sub (r : Profile b S X) (s : Profile b S Y) (t : Profile b S Z)
    (h : corner X Y Z) (rx : r.rank = t.rank) (ry : s.rank = t.rank) :
    ∀ k ∈ t.top, k ∈ r.top ∨ k ∈ s.top := by
  rintro ⟨g,p⟩ hp
  obtain ⟨hg,mem,e⟩ := (t.spec g p).mp hp
  rcases r.support s t h g hg p mem (by omega) (by omega) (by omega) with a | a
  · exact .inl ((r.spec g p).mpr ⟨hg,a,by omega⟩)
  · exact .inr ((s.spec g p).mpr ⟨hg,a,by omega⟩)

theorem impossible_edges (X Y : G → Prop) (g z : G) :
    delta g (inter X Y) z → delta g (inter (compl X) Y) z → delta g Y z → False := by
  unfold delta inter compl
  grind

/-- The adjacent-corner capacity contradiction in Lemma 2.10(2).
The two exclusions are the stabiliser conclusions of the first descent. -/
theorem capacity_contradiction (r : Profile b S X) (s : Profile b S Y)
    (c : Profile b S (inter X Y)) (d : Profile b S (inter (compl X) Y))
    (rs : r.rank = s.rank) (rc : r.rank = c.rank) (rd : r.rank = d.rank)
    (cap : s.top.length = r.top.length)
    (mc : r.top.length ≤ c.top.length) (md : r.top.length ≤ d.top.length)
    (ec : ∀ k ∈ c.top, k ∉ r.top) (ed : ∀ k ∈ d.top, k ∉ r.top) : False := by
  have sc : ∀ k ∈ c.top, k ∈ s.top := fun k hk =>
    (r.top_sub s c ⟨_,_,.inl rfl,.inl rfl,rfl⟩ rc (rs.symm.trans rc) k hk).resolve_left (ec k hk)
  have sd : ∀ k ∈ d.top, k ∈ s.top := fun k hk =>
    (r.top_sub s d ⟨_,_,.inr rfl,.inl rfl,rfl⟩ rd (rs.symm.trans rd) k hk).resolve_left (ed k hk)
  have disj : ∀ k ∈ c.top, k ∉ d.top := by
    rintro ⟨g,p⟩ hk hl
    obtain ⟨hg,pc,e⟩ := (c.spec g p).mp hk
    obtain ⟨_,pd,_⟩ := (d.spec g p).mp hl
    obtain ⟨_,ps,_⟩ := (s.spec g p).mp (sc _ hk)
    obtain ⟨z,hc,hd,hs⟩ := detectThree (c.exp g hg) (d.exp g hg) (s.exp g hg) p
      (fun a ha => Nat.le_trans (c.bound g hg a ha) (by omega))
      (fun a ha => Nat.le_trans (d.bound g hg a ha) (by omega))
      (fun a ha => Nat.le_trans (s.bound g hg a ha) (by omega))
    exact impossible_edges X Y g z (hc.mpr pc) (hd.mpr pd) (hs.mpr ps)
  have sz := two_samples (bound_of_cover (fun k => k ∈ s.top) s.top (fun _ h => h))
    c.top d.top c.nd d.nd sc sd disj
  have := r.pos
  omega

end Kropholler
