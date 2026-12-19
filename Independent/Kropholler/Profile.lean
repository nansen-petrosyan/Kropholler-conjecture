import Kropholler.Expand
import Kropholler.Descent
namespace Kropholler
open Grp
variable {G : Type u} [Grp G] {b : Basis G} {S : List G} {X Y : G → Prop}
local postfix:max "⁻" => Grp.inverse

/-- Connectedness expressed by the boundary criterion. -/
def Connected (S : List G) : Prop := ∀ X : G → Prop,
  (∃ x, X x) → (∃ y, ¬ X y) → ∃ s ∈ S, ∃ z, delta s X z

theorem profileExists (exp : ∀ s, s ∈ S → Nonempty (Expansion b (delta s X)))
    (nonzero : ∃ s ∈ S, ∃ z, delta s X z) : Nonempty (Profile b S X) := by
  classical
  let E := fun s hs => Classical.choice (exp s hs)
  let terms := fun s => if h : s ∈ S then (E s h).terms else []
  let all := S.flatMap fun s => (terms s).map fun a => (s,a)
  have mem : ∀ s d, (s,d) ∈ all ↔ ∃ h : s ∈ S, d ∈ (E s h).terms := by
    intro s d
    constructor
    · intro hm
      obtain ⟨t,ht,h⟩ := List.mem_flatMap.mp hm
      obtain ⟨a,ha,e⟩ := List.mem_map.mp h
      cases e
      exact ⟨ht,by simpa [terms,ht] using ha⟩
    · rintro ⟨hs,hd⟩
      exact List.mem_flatMap.mpr ⟨s,hs,List.mem_map.mpr ⟨d,by simpa [terms,hs] using hd,rfl⟩⟩
  obtain ⟨s,hs,z,hz⟩ := nonzero
  have odd := ((E s hs).parity z).mp hz
  obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil (hits (E s hs).terms z)
    (by intro e; rw [e] at odd; contradiction)
  have inall := (mem s a).mpr ⟨hs,(hits_mem.mp ha).1⟩
  obtain ⟨⟨t,p⟩,hp,mx⟩ := greatest (fun k => k.2.height) all
    (by intro e; rw [e] at inall; contradiction)
  obtain ⟨top,nd,ht⟩ := max_sample (bound_of_cover
    (fun k => k ∈ all ∧ k.2.height = p.height) all (fun _ h => h.1))
  have pos := (ht (t,p)).mpr ⟨hp,rfl⟩
  refine ⟨⟨E,p.height,fun g hg d hd => mx (g,d) ((mem g d).mpr ⟨hg,hd⟩),
    top,nd,?_,?_⟩⟩
  · cases top with
    | nil => contradiction
    | cons => simp
  · intro g d; rw [ht,mem]; simp [and_assoc]

theorem profiles (S : List G) (conn : Connected S) (H : Sub G) (A : G → Prop)
    (le : leftInv H A) (ri : rightInv H A) (al : almost H A) :
    ∃ b : Basis G, (∀ P ∈ b.types, Intersection H P) ∧
      ∀ B, Algebra A B → (∃ x, B x) → (∃ y, ¬ B y) → Nonempty (Profile b S B) := by
  obtain ⟨ks,cl,ty,unif⟩ := uniformCosetAlgebra S H A le ri al
  exact ⟨makeBasis ks cl,by
    intro P hp; obtain ⟨Q,hq,rfl⟩ := List.mem_map.mp hp
    exact ty _ (normal_mem cl hq).1,fun B hb l r =>
      profileExists (fun s hs => expand cl (unif B hb s hs)) (conn B l r)⟩

theorem shiftProfile (r : Profile b S X) (g : G)
    (eq : ∀ s z, delta s Y z ↔ tr g (delta s X) z) :
    ∃ d : Profile b S Y, d.rank = r.rank ∧ d.top.length = r.top.length := by
  let e := fun s (h : s ∈ S) => (r.exp s h).shift g
  let exp : ∀ s, s ∈ S → Expansion b (delta s Y) := fun s h =>
    ⟨(e s h).terms,(e s h).nd,fun z => (eq s z).trans ((e s h).parity z)⟩
  let f := fun p : G × Atom b => (p.1,p.2.shift g)
  refine ⟨⟨exp,r.rank,?_,r.top.map f,?_,?_,?_⟩,rfl,List.length_map f⟩
  · intro s hs d hd
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (show d ∈ (r.exp s hs).terms.map (Atom.shift g) from hd)
    exact r.bound s hs a ha
  · apply List.pairwise_map.mpr
    apply List.Pairwise.imp _ r.nd
    rintro ⟨s,a⟩ ⟨t,d⟩ ne h
    apply ne
    have x := congrArg (fun p : G × Atom b => (p.1,p.2.shift g⁻)) (show f (s,a) = f (t,d) from h)
    simpa [f,Atom.unshift] using x
  · simpa using r.pos
  · intro s d
    constructor
    · intro h
      obtain ⟨⟨t,a⟩,ha,eq'⟩ := List.mem_map.mp h
      cases eq'
      obtain ⟨ht,mem,hh⟩ := (r.spec _ _).mp ha
      exact ⟨ht,List.mem_map.mpr ⟨_,mem,rfl⟩,hh⟩
    · rintro ⟨hs,hd,hh⟩
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (show d ∈ (r.exp s hs).terms.map (Atom.shift g) from hd)
      exact List.mem_map.mpr ⟨(s,a),(r.spec s a).mpr ⟨hs,ha,hh⟩,rfl⟩

end Kropholler
