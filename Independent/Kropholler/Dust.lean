import Kropholler.Action
namespace Kropholler
open Grp Orientation Cuts
local postfix:max "⁻" => Grp.inverse
variable {G : Type u} [Grp G] {V : Type v} {P Q : Sub G} {B : Cut G}
def Dust (P : Sub G) (A : Cut G) :=
  ∃ l : List (G × G), ∀ x, A x → ∃ e ∈ l, e.1⁻ * x * e.2 ∈ P
def dustIdeal (P : Sub G) (o : G → V) : Ideal V where
  small A := Dust P (fun g => A (o g))
  none := ⟨[],by simp⟩
  down h sub := by
    obtain ⟨l,k⟩ := h
    exact ⟨l,fun x hx => k _ (sub _ hx)⟩
  add h k := by
    obtain ⟨l,a⟩ := h
    obtain ⟨m,b⟩ := k
    refine ⟨l++m,?_⟩
    rintro x (hx|hx)
    · obtain ⟨e,he,v⟩ := a _ hx
      exact ⟨_,List.mem_append.mpr (.inl he),v⟩
    · obtain ⟨e,he,v⟩ := b _ hx
      exact ⟨_,List.mem_append.mpr (.inr he),v⟩

theorem dustInv (T : Symmetry G V) (P : Sub G) (o : G → V)
    (eq : ∀ g x, o (g*x) = T.go g (o x)) : T.Invariant (dustIdeal P o) := by
  rintro a A ⟨l,k⟩
  refine ⟨l.map (fun e => (a*e.1,e.2)),?_⟩
  intro x hx
  obtain ⟨e,he,v⟩ := k (a⁻*x) (by change A (o (a⁻*x)); rw [eq]; exact hx)
  exact ⟨_,List.mem_map.mpr ⟨_,he,rfl⟩,by simpa [assoc] using v⟩

theorem dust_of_fin {a : G} (le : Pre Q (conj a P)) (f : RelFin Q B) : Dust P B := by
  obtain ⟨l,h⟩ := f.virtual le
  refine ⟨l.map (fun g => (a,g⁻*a)),?_⟩
  intro x hx
  obtain ⟨g,hg,k⟩ := h _ hx
  change a⁻ * (x*g⁻) * a ∈ P at k
  exact ⟨_,List.mem_map.mpr ⟨_,hg,rfl⟩,by simpa [assoc] using k⟩

theorem thick (al : almost P B) (big : ¬ RelFin P B) (l : List G) :
    ∃ x, ∀ y ∈ l, B (x*y) := by
  classical
  apply Classical.byContradiction
  intro no
  apply big
  apply RelFin.pieces l (fun y => delta y B) (fun y _ => al y)
  intro x hx
  exact Classical.byContradiction fun bad =>
    no ⟨x,fun y hy => Classical.byContradiction fun nn => bad ⟨y,hy,fun e => nn (e.mp hx)⟩⟩

def regular (G : Type u) [Grp G] : Act G G where
  go a x := a*x
  id := unit
  mul := assoc
def translations (G : Type u) [Grp G] : Moves G (G → Prop) where
  act := tr
  one := 1
  mul := (· * ·)
  inv := inverse
  unit := tr_one
  comp := tr_mul
  undo := tr_undo

theorem escapeP (big : ¬ RelFin P B) (a : G) :
    (translations G).Escapes (lc P a) := by
  classical
  intro l
  apply Classical.byContradiction
  intro no
  have h : ∀ x, lc P x ∈ l := by
    intro x
    have u : tr (x*a⁻) (lc P a) ∈ l := Classical.byContradiction fun k => no ⟨_,k⟩
    simpa [tr_lc] using u
  letI : Nonempty G := ⟨1⟩
  obtain ⟨m,k⟩ := finite_reps (lc P) l h
  apply big
  refine ⟨m.map inverse,?_⟩
  intro x _
  obtain ⟨f,hf,e⟩ := k x⁻
  have mem : lc P f x⁻ := by rw [e]; exact lc_self _ _
  exact ⟨_,List.mem_map.mpr ⟨_,hf,rfl⟩,by simpa [rc] using P.rev mem⟩

/-- Finite unions of double translates of P cannot be thick. -/
theorem notDust (al : almost P B) (big : ¬ RelFin P B) : ¬ Dust P B := by
  classical
  rintro ⟨l,hl⟩
  let sep := fun x y : G => ∀ e ∈ l, lc P (x*e.2) ≠ lc P (y*e.2)
  have build : ∀ n : Nat, ∃ s : List G, s.length = n ∧ s.Pairwise sep := by
    intro n
    induction n with
    | zero => exact ⟨[],rfl,by simp⟩
    | succ n ih =>
      obtain ⟨s,len,pair⟩ := ih
      let ms := l.map (fun e => lc P e.2)
      let ls := s.flatMap fun y => l.map (fun e => lc P (y*e.2))
      obtain ⟨g,hg⟩ := (translations G).avoid ms (by
        intro m hm; obtain ⟨e,_,rfl⟩ := List.mem_map.mp hm; exact escapeP big _) ls
      refine ⟨g::s,by simp [len],List.pairwise_cons.mpr ⟨?_,pair⟩⟩
      intro y hy e he eq
      have u := hg _ (List.mem_map.mpr ⟨_,he,rfl⟩)
      change tr g (lc P e.2) ∉ ls at u
      rw [tr_lc,eq] at u
      exact u (List.mem_flatMap.mpr ⟨_,hy,List.mem_map.mpr ⟨_,he,rfl⟩⟩)
  obtain ⟨s,len,pair⟩ := build (l.length+1)
  obtain ⟨x,hx⟩ := thick al big s
  have pick : ∀ y, ∃ e : G × G, y ∈ s → e ∈ l ∧ lc P e.1 (x*(y*e.2)) := by
    intro y
    by_cases hy : y ∈ s
    · obtain ⟨e,he,k⟩ := hl _ (hx y hy)
      exact ⟨e,fun _ => ⟨he,by simpa [lc,assoc] using k⟩⟩
    · exact ⟨(1,1),fun h => (hy h).elim⟩
  let f := fun y => (pick y).choose
  have prop : ∀ y ∈ s, f y ∈ l ∧ lc P (f y).1 (x*(y*(f y).2)) := fun y hy => (pick y).choose_spec hy
  have nd : (s.map f).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ pair
    intro a b ha hb ab eq
    have u := (prop a ha).2
    rw [eq] at u
    have v := (prop b hb).2
    have same := (lc_same u).symm.trans (lc_same v)
    exact ab _ (prop b hb).1 (by simpa [tr_lc] using congrArg (tr x⁻) same)
  have le := sample_le _ l nd (by
    intro e he; obtain ⟨y,hy,rfl⟩ := List.mem_map.mp he; exact (prop y hy).1)
  rw [List.length_map,len] at le; omega
end Kropholler
