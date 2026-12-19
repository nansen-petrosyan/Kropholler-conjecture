import Kropholler.Bridge
namespace Kropholler
open Grp Orientation Cuts Walls
local postfix:max "⁻" => Grp.inverse
variable {G : Type u} [Grp G] {V : Type v} {P Q H : Sub G}

namespace Act
variable (T : Act G V)
def couple (x y : V) : Cut V := fun z => z = x ∨ z = y
theorem couple_go (a : G) (x y : V) : T.sets.go a (couple x y) =
    couple (T.go a x) (T.go a y) := by
  funext z
  have h : ∀ u, T.go a⁻ z = u ↔ z = T.go a u :=
    fun u => ⟨fun p => by rw [← p,Act.redo],fun p => by rw [p,Act.undo]⟩
  exact propext (or_congr (h x) (h y))
abbrev Mid (x y : V) := {C : Cut V // ∃ a, T.sets.go a (couple x y) = C}
def mid (x y : V) : T.Mid x y := ⟨_,1,T.sets.id _⟩
noncomputable def subdivide (x y : V) : Act G (Sum V (T.Mid x y)) where
  go g := Sum.map (T.go g) (fun m => ⟨T.sets.go g m.val,by
    obtain ⟨a,h⟩ := m.property
    exact ⟨g*a,by rw [T.sets.mul,h]⟩⟩)
  id z := by cases z <;> simp [T.id,Subtype.ext_iff,T.sets.id]
  mul a b z := by cases z <;> simp [T.mul,Subtype.ext_iff,T.sets.mul]
theorem mid_eq {x y : V} (a b : G)
    (h : (T.go a x = T.go b x ∧ T.go a y = T.go b y) ∨
    (T.go a x = T.go b y ∧ T.go a y = T.go b x)) :
    (T.subdivide x y).go a (.inr (T.mid x y)) =
    (T.subdivide x y).go b (.inr (T.mid x y)) := by
  apply congrArg Sum.inr
  apply Subtype.ext
  change T.sets.go a (couple x y) = T.sets.go b (couple x y)
  rw [couple_go,couple_go]
  rcases h with h|h <;> funext z <;> simp [couple,h.1,h.2,or_comm]
end Act
namespace NestedData
variable {d : NestedData G V P H} {x y : d.X}
open Act
theorem across.noMid (h : d.across d.A x y) (m : d.R.Mid x y)
    (fix : ∀ g, (d.R.subdivide x y).go g (.inr m) = .inr m) : False := by
  obtain ⟨b,hb⟩ := m.property
  have k : ∀ g, d.R.sets.go g (couple x y) = m.val := by
    intro g
    have u := congrArg Subtype.val (Sum.inr.inj (fix (g*b⁻)))
    change d.R.sets.go (g*b⁻) m.val = m.val at u
    simpa only [← hb,Act.mul,Act.undo] using u
  have z : ∀ g, couple (d.R.go g x) (d.R.go g y) = couple x y := by
    intro g
    rw [← couple_go,k,← k 1,Act.id]
  apply d.large d.deep.1
  refine ⟨[d.A,compl d.A],?_⟩
  rintro _ ⟨g,_,rfl⟩
  have p : couple (d.R.go g⁻ x) (d.R.go g⁻ y) x := by rw [z]; exact .inl rfl
  have q : couple (d.R.go g⁻ x) (d.R.go g⁻ y) y := by rw [z]; exact .inr rfl
  have ne : x ≠ y := fun e => h.2.2 (e ▸ h.2.1)
  have r := h.move g⁻
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  rcases p with p|p <;> rcases q with q|q
  · exact (ne (p.trans q.symm)).elim
  · rw [← p,← q] at r; exact .inl (h.label r)
  · rw [← p,← q] at r; exact .inr (h.rev.label r)
  · exact (ne (p.trans q.symm)).elim

theorem across.subdivision (h : d.across d.A x y) {a : G}
    (rev : d.R.go a x = y ∧ d.R.go a y = x) :
    OneEdge (d.R.subdivide x y) (.inl x) (.inr (d.R.mid x y)) H ∧
    (d.R.subdivide x y).pairs.stab (.inl x,.inr (d.R.mid x y)) = d.R.pairs.stab (x,y) := by
  let S := d.R.subdivide x y
  let m : Sum d.X (d.R.Mid x y) := .inr (d.R.mid x y)
  have sameMid : ∀ g, S.go (g*a) m = S.go g m :=
    fun g => d.R.mid_eq _ _ (.inr (by rw [Act.mul,Act.mul,rev.1,rev.2]; exact ⟨rfl,rfl⟩))
  have unique : ∀ g, d.R.go g x = x → S.go g m = m → d.R.go g y = y := by
    intro g p q
    have e := congrArg Subtype.val (Sum.inr.inj q)
    change d.R.sets.go g (couple x y) = couple x y at e
    rw [couple_go,p] at e
    have u : couple x (d.R.go g y) y := by rw [e]; exact .inr rfl
    exact (u.resolve_left (fun k => h.2.2 (k.symm ▸ h.2.1))).symm
  have midfix : ∀ g, d.R.go g x = x → d.R.go g y = y → S.go g m = m := by
    intro g p q
    exact (d.R.mid_eq (x := x) (y := y) g 1 (.inl (by simp [p,q,d.R.id]))).trans (S.id m)
  refine ⟨⟨?_,?_,?_,?_⟩,?_⟩
  · intro C eq
    have k : ∀ g, C (.inl (d.R.go g x)) = C (S.go g m) := eq
    have z : ∀ u v, C (.inl u) = C (.inl v) := by
      apply h.conn (fun u => C (.inl u))
      intro g
      simpa only [Act.mul,rev.1] using (k g).trans
        ((congrArg C (sameMid g).symm).trans (k (g*a)).symm)
    have all : ∀ u, C u = C (.inl x) := by
      rintro (u|u)
      · exact z _ _
      obtain ⟨b,hb⟩ := u.property
      have e : S.go b m = .inr u := congrArg Sum.inr (Subtype.ext hb)
      rw [← e,← k]; exact z _ _
    exact fun u v => (all u).trans (all v).symm
  · let C := Sum.elim (fun t : d.X => t.take d.A)
      (fun u : d.R.Mid x y => ∀ t, u.val t → t.take d.A)
    refine ⟨C,h.2.1,fun k => h.2.2 (k y (.inr rfl)),?_⟩
    intro g ne
    have e : C (S.go g m) ↔ (d.R.go g x).take d.A ∧ (d.R.go g y).take d.A := by
      change (∀ t, d.R.sets.go g (couple x y) t → t.take d.A) ↔ _
      rw [couple_go]
      exact ⟨fun u => ⟨u _ (.inl rfl),u _ (.inr rfl)⟩,by rintro ⟨u,v⟩ _ (rfl|rfl) <;> assumption⟩
    change (d.R.go g x).take d.A ≠ C (S.go g m) at ne
    rw [propext e] at ne
    have r := across.unique (x := d.R.go g x) (y := d.R.go g y)
      ⟨(h.move g).1,by grind,by grind⟩ h
    exact ⟨congrArg Sum.inl r.1,midfix g r.1 r.2⟩
  · rintro (u|u) fix
    · exact d.noFixed u fun g => Sum.inl.inj (fix g)
    · exact h.noMid u fix
  · rcases h.centre with ⟨u,k⟩|⟨_,b,k⟩
    · exact ⟨.inl u,fun g hg => congrArg Sum.inl (k g hg)⟩
    refine ⟨S.go b m,fun g hg => ?_⟩
    rw [← Act.mul]
    exact d.R.mid_eq _ _ (by simpa only [Act.mul] using k g hg)
  · apply sub_ext; intro g
    change ((Sum.inl (d.R.go g x) : Sum d.X (d.R.Mid x y)),S.go g m) = (Sum.inl x,m) ↔
      (d.R.go g x,d.R.go g y) = (x,y)
    rw [Prod.mk.injEq,Sum.inl.injEq,Prod.mk.injEq]
    exact ⟨fun k => ⟨k.1,unique g k.1 k.2⟩,fun k => ⟨k.1,midfix g k.1 k.2⟩⟩
end NestedData
end Kropholler
