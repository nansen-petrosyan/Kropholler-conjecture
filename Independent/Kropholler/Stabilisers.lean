import Kropholler.Detection
namespace Kropholler
open Grp
variable {G : Type u} [Grp G] {b : Basis G} {F : G → Prop}
local postfix:max "⁻" => Grp.inverse

theorem tr_lc (g : G) (P : Sub G) (x : G) : tr g (lc P x) = lc P (g*x) := by
  funext y; simp [tr,lc,assoc]

def Atom.shift (g : G) (a : Atom b) : Atom b :=
  ⟨a.P,a.ok,tr g a.carrier,⟨g*a.rep,by rw [a.eq_lc,tr_lc]⟩⟩

theorem Atom.unshift (g : G) (a : Atom b) : (a.shift g).shift g⁻ = a := by
  refine Atom.ext ?_ ?_
  · rfl
  funext x
  simp [shift,tr]

theorem shift_hits (g : G) (l : List (Atom b)) (z : G) :
    hits (l.map (Atom.shift g)) z = (hits l (g⁻*z)).map (Atom.shift g) := by
  classical
  induction l with
  | nil => simp [hits]
  | cons a l ih =>
    unfold hits at *
    simp only [List.map_cons,List.filter_cons,ih]
    change (if decide (a.carrier (g⁻ * z)) = true then _ else _) = _
    split <;> simp_all

def Expansion.shift (r : Expansion b F) (g : G) : Expansion b (tr g F) where
  terms := r.terms.map (Atom.shift g)
  nd := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp _ r.nd
    intro a d ne eq
    exact ne (by simpa [Atom.unshift] using congrArg (Atom.shift g⁻) eq)
  parity z := by rw [shift_hits,List.length_map]; exact r.parity _

theorem Expansion.permutes (r : Expansion b F) (P : Sub G) (inv : leftInv P F)
    (a : Atom b) (ha : a ∈ r.terms) (g : G) (hg : g ∈ P) : a.shift g ∈ r.terms := by
  have eq : tr g F = F := funext fun x => propext (inv _ (P.rev hg) x)
  have rr : ∃ s : Expansion b F, s.terms = (r.shift g).terms := by
    exact ⟨⟨(r.shift g).terms,(r.shift g).nd,fun z =>
      (iff_of_eq (congrFun eq.symm z)).trans ((r.shift g).parity z)⟩,rfl⟩
  obtain ⟨s,hs⟩ := rr
  apply (s.unique r _).mp
  rw [hs]
  exact List.mem_map.mpr ⟨a,ha,rfl⟩

def Atom.stab (a : Atom b) := conj a.rep a.P

theorem Atom.shift_eq (a : Atom b) (x y : G) (e : a.shift x = a.shift y) :
    lc a.stab x y := by
  have eq : tr x a.carrier = tr y a.carrier := congrArg Atom.carrier e
  rw [a.eq_lc,tr_lc,tr_lc] at eq
  have h : lc a.P (x*a.rep) (y*a.rep) := by rw [eq]; exact lc_self _ _
  change a.rep⁻ * (x⁻ * y) * a.rep ∈ a.P
  simpa [lc,assoc] using h

theorem Expansion.lower (r : Expansion b F) (P : Sub G) (inv : leftInv P F)
    (a : Atom b) (ha : a ∈ r.terms) : Pre P a.stab := by
  classical
  have pick : ∀ d : Atom b, ∃ x : G, (∃ g, g ∈ P ∧ a.shift g = d) →
      x ∈ P ∧ a.shift x = d := by
    intro d
    by_cases h : ∃ g, g ∈ P ∧ a.shift g = d
    · exact ⟨h.choose,fun _ => h.choose_spec⟩
    · exact ⟨1,fun he => (h he).elim⟩
  refine ⟨r.terms.map (fun d => (pick d).choose),?_⟩
  intro g hg
  obtain ⟨hx,e⟩ := (pick (a.shift g)).choose_spec ⟨_,hg,rfl⟩
  exact ⟨_,List.mem_map.mpr ⟨_,r.permutes P inv a ha g hg,rfl⟩,hx,a.shift_eq _ _ e⟩

/-- A right coset meeting the chosen left coset controls its conjugate stabiliser. -/
theorem transfer (K P : Sub G) (x z y : G) (hx : lc K x y) (hy : rc P z y)
    (v : Pre K (conj z⁻ P)) : Pre (conj x K) P := by
  obtain ⟨fs,hfs⟩ := v
  have same : ∀ a, a ∈ conj x K ↔ y⁻ * a * y ∈ K := by
    intro a
    change x⁻ * a * x ∈ K ↔ _
    constructor
    · intro h
      have e := K.prod (K.prod (K.rev hx) h) hx
      simpa [assoc] using e
    · intro h
      have e := K.prod (K.prod hx h) (K.rev hx)
      simpa [assoc] using e
  refine ⟨fs.map (fun f => y*f*y⁻),?_⟩
  intro a ha
  obtain ⟨f,hf,hk,h⟩ := hfs _ ((same a).mp ha)
  refine ⟨_,List.mem_map.mpr ⟨f,hf,rfl⟩,(same _).mpr (by simpa [assoc] using hk),?_⟩
  change (z⁻)⁻ * (f⁻ * (y⁻ * a * y)) * z⁻ ∈ P at h
  have e := P.prod (P.prod hy h) (P.rev hy)
  simpa [lc,assoc] using e

theorem Expansion.upper (r : Expansion b F) (P : Sub G) (fin : RelFin P F)
    (a : Atom b) (ha : a ∈ r.terms)
    (mx : ∀ d ∈ r.terms, Pre a.P d.P → a.P = d.P) : Pre a.stab P := by
  classical
  obtain ⟨fs,cov⟩ := fin
  let ls := fs.map (fun z => (z,conj z⁻ P))
  let ds := (r.terms.filter (fun d => decide (d ≠ a))).map fun d => (d.rep,d.P)
  have cover : ∀ z, lc a.P a.rep z → ∃ c ∈ ls ++ ds, lc c.2 c.1 z := by
    intro z hz
    by_cases other : ∃ d ∈ r.terms, d ≠ a ∧ d.carrier z
    · obtain ⟨d,hd,ne,hit⟩ := other
      rw [d.eq_lc] at hit
      exact ⟨(d.rep,d.P),List.mem_append.mpr (.inr (List.mem_map.mpr
        ⟨d,List.mem_filter.mpr ⟨hd,decide_eq_true ne⟩,rfl⟩)),hit⟩
    have test := r.test a z (by rw [a.eq_lc]; exact hz)
      (fun d hd h => Classical.byContradiction (fun ne => other ⟨d,hd,ne,h⟩))
    obtain ⟨f,hf,hit⟩ := cov z (test.mpr ha)
    refine ⟨(f,conj f⁻ P),List.mem_append.mpr (.inl (List.mem_map.mpr ⟨_,hf,rfl⟩)),?_⟩
    change f⁻ ⁻ * (f⁻ * z) * f⁻ ∈ P
    simpa using hit
  obtain ⟨c,hc,hpre,y,hy,hit⟩ := cosetCover _ _ _ cover
  rcases List.mem_append.mp hc with mem | mem
  · obtain ⟨f,hf,rfl⟩ := List.mem_map.mp mem
    change f⁻ ⁻ * (f⁻ * y) * f⁻ ∈ P at hit
    exact transfer _ _ _ _ _ hy (by simpa [rc] using hit) hpre
  · obtain ⟨d,hd,rfl⟩ := List.mem_map.mp mem
    obtain ⟨hd,ne⟩ := List.mem_filter.mp hd
    have eq := mx d hd hpre
    apply False.elim
    apply of_decide_eq_true ne
    apply Atom.ext eq.symm
    change lc d.P d.rep y at hit
    rw [d.eq_lc,a.eq_lc,lc_same hit,lc_same hy,eq]

end Kropholler
