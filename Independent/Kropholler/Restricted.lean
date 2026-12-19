import Kropholler.Forbidden
namespace Kropholler
open Grp Orientation Seed
variable {G : Type u} [Grp G] {S : List G} {P H : Sub G} {B A : G → Prop}
local postfix:max "⁻" => Grp.inverse

def Full (cs : List (Seed P B)) (D E : G → Prop) : Prop :=
  ∀ U V, side D U → side E V → ∃ X, Clear cs X ∧ chosen X U ∧ chosen X V

theorem move_side {D E : G → Prop} (a : G) (h : side D E) : side (tr a D) (tr a E) := by
  rcases h with rfl | rfl
  · exact .inl rfl
  · exact .inr rfl

theorem Full.cross {cs : List (Seed P B)} {g : G} (h : Full cs B (tr g B)) :
    Cross B (tr g B) := by
  intro U V hu hv
  obtain ⟨X,hx,u,v⟩ := h U V hu hv
  have a : WallSide B U := ⟨1,by rw [tr_one]; exact hu⟩
  obtain ⟨x,m,n⟩ := (hx.1.2 U V).2 a ⟨g,hv⟩
  exact ⟨x,m.mpr u,n.mpr v⟩

theorem seedList (gen : Generates S) (adm : Admissible H A P B)
    (sm : SmallCorners P B) (fs : List G) :
    ∃ cs : List (Seed P B), ∀ f ∈ fs, ¬ Pre P (conj f P) →
      ∃ c ∈ cs, side (tr f B) c.E := by
  classical
  induction fs with
  | nil => exact ⟨[],by simp⟩
  | cons f fs ih =>
    obtain ⟨cs,h⟩ := ih
    by_cases ne : Pre P (conj f P)
    · refine ⟨cs,?_⟩
      intro g hg hn
      rcases List.mem_cons.mp hg with rfl | hg
      · contradiction
      · exact h g hg hn
    · obtain ⟨c,k⟩ := sm.seed gen adm f ne
      refine ⟨c::cs,?_⟩
      intro g hg hn
      rcases List.mem_cons.mp hg with rfl | hg
      · exact ⟨_,by simp,k⟩
      obtain ⟨d,hd,v⟩ := h g hg hn
      exact ⟨_,by simp [hd],v⟩

theorem finite_translates (le : leftInv P B) (f : G) (h : Pre P (conj f P)) :
    FiniteSet (fun D => ∃ p, p ∈ P ∧ D = tr p (tr f B)) := by
  obtain ⟨l,hl⟩ := h
  refine ⟨l.map (fun a => tr a (tr f B)),?_⟩
  rintro D ⟨p,hp,rfl⟩
  obtain ⟨a,ha,_,k⟩ := hl _ hp
  refine List.mem_map.mpr ⟨_,ha,?_⟩
  have e := tr_fixed (left_tr le f) k
  calc
    _ = tr a (tr (a⁻*p) (tr f B)) := by rw [e]
    _ = _ := by rw [← tr_mul,redo]

theorem survivors (gen : Generates S) (adm : Admissible H A P B)
    (ri : rightInv H A) (sm : SmallCorners P B) :
    ∃ cs : List (Seed P B), FiniteSet (fun D => (∃ g, D = tr g B) ∧ Full cs B D) := by
  classical
  obtain ⟨fs,hfs⟩ := doubleBound S gen P B adm.ai (adm.right ri)
  obtain ⟨cs,sel⟩ := seedList gen adm sm fs
  let good := fs.filter fun f => decide (Pre P (conj f P))
  obtain ⟨l,hl⟩ := combine good (fun f D => ∃ p, p ∈ P ∧ D = tr p (tr f B))
    (fun f hf => finite_translates adm.left f (of_decide_eq_true (List.mem_filter.mp hf).2))
  refine ⟨cs,l,?_⟩
  rintro D ⟨⟨g,rfl⟩,h⟩
  obtain ⟨f,hf,p,q,hp,hq,rfl⟩ := hfs g h.cross
  have eq : tr (p*f*q) B = tr p (tr f B) := by rw [tr_mul,tr_fixed adm.left hq,tr_mul]
  rw [eq] at h ⊢
  have pre : Pre P (conj f P) := by
    apply Classical.byContradiction
    intro n
    obtain ⟨c,hc,k⟩ := sel f hf n
    have hd := move_side p c.d
    rw [tr_fixed adm.left hp] at hd
    obtain ⟨X,hx,u,v⟩ := h _ _ hd (move_side p k)
    exact hx.2 (movePair p c.pair) ⟨⟨_,hc,p,rfl⟩,u,v⟩
  exact hl _ ⟨f,List.mem_filter.mpr ⟨hf,decide_eq_true pre⟩,p,hp,rfl⟩

/-- Group-level output of the orientation construction. Finitely many
translates cross the base wall on the invariant set of clear vertices. -/
theorem restricted (S : List G) (gen : Generates S) (H : Sub G) (A : G → Prop)
    (le : leftInv H A) (ri : rightInv H A) (al : almost H A) (pr : proper H A) :
    ∃ (P : Sub G) (B : G → Prop) (cs : List (Seed P B)),
      Admissible H A P B ∧ rightInv H B ∧ (∃ K, Intersection H K ∧ Comm P K) ∧
      (∀ a X, Clear cs X → Clear cs (moveV B a X)) ∧
      (∃ X, Clear cs X ∧ FiniteOrbit (leftMoves H) X) ∧
      FiniteSet (fun D => (∃ g, D = tr g B) ∧ Full cs B D) := by
  obtain ⟨P,B,adm,rb,sm,ty⟩ := reduction S gen H A le ri al pr
  obtain ⟨cs,h⟩ := survivors gen adm ri sm
  exact ⟨P,B,cs,adm,rb,ty,fun a _ => clear_move adm.left adm.ai a,
    Seed.eliminate cs adm.left adm.ai rb (adm.right ri),h⟩

end Kropholler
