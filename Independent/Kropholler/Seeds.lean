import Kropholler.Walls
namespace Kropholler
open Grp Orientation
variable {G : Type u} [Grp G] {B D E : G → Prop} {P Q H : Sub G}
local postfix:max "⁻" => Grp.inverse

theorem small_pre {S : List G} (gen : Generates S) (al : almost Q E)
    (pr : proper Q E) (sm : Small (leftMoves P) E) : Pre P Q := by
  obtain ⟨s,_,x,hx⟩ := gen.connected E pr.nonempty.1 pr.nonempty.2
  obtain ⟨fs,hfs⟩ := al s
  letI : Nonempty {x // x ∈ P} := ⟨⟨1,P.id⟩⟩
  obtain ⟨l,hl⟩ := sm
  obtain ⟨as,ha⟩ := finite_reps (fun a : {x // x ∈ P} => tr a.val E) l
    (fun a => hl _ ⟨a,rfl⟩)
  apply recenter (as.flatMap fun a => fs.map fun f => a.val*x*f⁻)
  intro g hg
  obtain ⟨a,h,e⟩ := ha ⟨g,hg⟩
  have hh : delta s (tr g E) (a.val*x) := by
    change tr a.val E = tr g E at e
    rw [← e,delta_tr]; simpa [tr] using hx
  rw [delta_tr] at hh
  obtain ⟨f,hf,hk⟩ := hfs _ hh
  refine ⟨_,List.mem_flatMap.mpr ⟨_,h,List.mem_map.mpr ⟨_,hf,rfl⟩⟩,?_⟩
  simpa [lc,assoc] using Q.rev hk

structure Seed (P : Sub G) (B : G → Prop) where
  D : G → Prop
  E : G → Prop
  d : side B D
  wall : WallSide B E
  away : ¬ E 1
  inf : ¬ Small (leftMoves P) E
  finite : ∃ L : Sub G, leftInv L D ∧ leftInv L E ∧ RelFin L (inter D E)

theorem SmallCorners.seed {S : List G} (gen : Generates S)
    {A : G → Prop} (adm : Admissible H A P B)
    (sm : SmallCorners P B) (g : G) (ne : ¬ Pre P (conj g P)) :
    ∃ c : Seed P B, side (tr g B) c.E := by
  classical
  obtain ⟨E,he,miss⟩ := away B (g⁻ * 1)
  obtain ⟨one,two⟩ := sm g E he miss ne
  have aux : ∃ D, side B D ∧ RelFin (meet P (conj g P)) (inter D (tr g E)) := by
    by_cases rev : Pre (conj g P) P
    · rcases two rev with h | h
      · exact ⟨_,.inl rfl,h⟩
      · exact ⟨_,.inr rfl,h⟩
    obtain ⟨D,hd,m⟩ := away B g
    exact ⟨D,hd,one rev _ hd m⟩
  obtain ⟨D,hd,fin⟩ := aux
  have hs : side (tr g B) (tr g E) := by
    rcases he with rfl | rfl
    · exact .inl rfl
    · exact .inr rfl
  have k := adm.other he
  exact ⟨⟨D,tr g E,hd,⟨g,hs⟩,miss,
      fun h => ne (small_pre gen (almost_tr k.ai g) (proper_tr k.prop g) h),
      ⟨meet P (conj g P),fun p hp => (adm.other hd).left p hp.1,
        fun q hq => left_tr k.left g q hq.2,fin⟩⟩,hs⟩

abbrev PairW (G : Type u) := (G → Prop) × (G → Prop)
def movePair (a : G) (i : PairW G) : PairW G := (tr a i.1,tr a i.2)
@[simp] theorem undoPair (a : G) (i : PairW G) : movePair a⁻ (movePair a i) = i := by
  simp [movePair]
@[simp] theorem redoPair (a : G) (i : PairW G) : movePair a (movePair a⁻ i) = i := by
  simp [movePair]

namespace Seed
def pair (c : Seed P B) : PairW G := (c.D,c.E)
def Forbidden (cs : List (Seed P B)) (i : PairW G) : Prop :=
  ∃ c ∈ cs, ∃ t, i = movePair t c.pair

theorem translated {cs : List (Seed P B)} {i : PairW G} (h : Forbidden cs i) (a : G) :
    Forbidden cs (movePair a i) := by
  obtain ⟨c,hc,t,rfl⟩ := h
  exact ⟨c,hc,a*t,by simp [movePair,tr_mul]⟩

theorem sides {cs : List (Seed P B)} {i : PairW G} (h : Forbidden cs i) :
    WallSide B i.1 ∧ WallSide B i.2 := by
  obtain ⟨c,hc,t,rfl⟩ := h
  have hd : WallSide B c.D := ⟨1,by rw [tr_one]; exact c.d⟩
  exact ⟨hd.move t,c.wall.move t⟩

theorem through (c : Seed P B) :
    FiniteSet (fun i : PairW G => (∃ a, i = movePair a c.pair) ∧ i.1 1 ∧ i.2 1) := by
  obtain ⟨L,ld,le,l,hl⟩ := c.finite
  refine ⟨l.map (fun f => movePair f⁻ c.pair),?_⟩
  rintro i ⟨⟨t,rfl⟩,h,k⟩
  obtain ⟨f,hf,hit⟩ := hl (t⁻*1) ⟨h,k⟩
  have lmem : t⁻ * f⁻ ∈ L := by simpa [rc] using hit
  have eq : tr f⁻ c.D = tr t c.D := by
    rw [← redo t f⁻,tr_mul t,tr_fixed ld lmem]
  have eq' : tr f⁻ c.E = tr t c.E := by
    rw [← redo t f⁻,tr_mul t,tr_fixed le lmem]
  exact List.mem_map.mpr ⟨_,hf,Prod.ext eq eq'⟩

end Seed
end Kropholler
