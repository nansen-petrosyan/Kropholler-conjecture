import Kropholler.Dual
namespace Kropholler
open Orientation Cuts Grp
local postfix:max "⁻" => Grp.inverse
variable {V : Type u} {G : Type v} [Grp G]
namespace Walls
variable {W : Walls V} {A B : Cut V} {e f : Edge W.Node}

theorem realise (X : W.Node) (ha : W.has A) (hb : W.has B) :
    ∃ x, A x = X.take A ∧ B x = X.take B := by
  classical
  have aux : ∀ D, W.has D → ∃ E, X.take E ∧ ∀ x, E x → D x = X.take D := by
    intro D hd
    by_cases h : X.take D
    · exact ⟨D,h,fun x k => propext (iff_of_true k h)⟩
    · exact ⟨compl D,(X.opposite _ hd).mpr h,fun x k => propext (iff_of_false k h)⟩
  obtain ⟨C,hc,u⟩ := aux _ ha
  obtain ⟨D,hd,v⟩ := aux _ hb
  obtain ⟨x,p,q⟩ := X.meet _ _ hc hd
  exact ⟨_,u x p,v x q⟩

theorem bd_rev (h : bd W.link (W.half A) e) : bd W.link (W.half A) (e.2,e.1) :=
  ⟨link_sym h.1,Ne.symm h.2⟩

theorem parallel (h : bd W.link (W.half A) e) (k : bd W.link (W.half A) f)
    (d : e.1.take B ≠ f.1.take B) : same A B ∨ crosses A B := by
  classical
  by_cases s : same A B
  · exact .inl s
  right
  have ha : W.has A := valid_diff h.2
  have hb := valid_diff d
  have aux : ∀ i : Prop, ∀ t, bd W.link (W.half A) t →
      ∃ x, A x = i ∧ B x = t.1.take B := by
    intro i t ht
    have u : t.1.take A ≠ t.2.take A := ht.2
    by_cases a : t.1.take A = i
    · rw [← a]; exact realise _ ha hb
    have b : t.2.take A = i := by grind
    have c : t.1.take B = t.2.take B := Classical.byContradiction fun ne =>
      s (link_flip ht.1 u ne)
    rw [← b,c]; exact realise _ ha hb
  apply four.mpr
  intro i j
  by_cases a : e.1.take B = j
  · rw [← a]; exact aux i e h
  have b : f.1.take B = j := by grind
  rw [← b]; exact aux i f k

theorem finite_boundary (fin : FiniteSet (fun B => W.has B ∧ crosses A B)) :
    FiniteSet (bd W.link (W.half A)) := by
  classical
  obtain ⟨l,hl⟩ := fin
  let s := A::compl A::l
  let code := fun X : W.Node => fun B => B ∈ s ∧ X.take B
  obtain ⟨m,hm⟩ := boundedImages s code (fun _ _ h => h.1)
  have inj : ∀ x y, bd W.link (W.half A) x → bd W.link (W.half A) y →
      code x.1 = code y.1 → x.1 = y.1 := by
    intro x y hx hy eq
    apply ext; intro B
    apply Classical.byContradiction; intro d
    have mem : B ∈ s := by
      rcases parallel hx hy d with (rfl|rfl)|k
      · simp [s]
      · simp [s]
      · simp [s,hl _ ⟨valid_diff d,k⟩]
    exact d (by simpa [code,mem] using congrFun eq B)
  refine fin_inj (t := fun p => p.1 ∈ m ∧ p.2 ∈ m)
    (f := fun x => (code x.1,code x.2)) ?_ ?_ ?_
  · refine ⟨m.flatMap fun x => m.map fun y => (x,y),?_⟩
    rintro ⟨a,b⟩ ⟨ha,hb⟩
    exact List.mem_flatMap.mpr ⟨_,ha,List.mem_map.mpr ⟨_,hb,rfl⟩⟩
  · exact fun x _ => ⟨hm _,hm _⟩
  · intro x y hx hy eq
    exact Prod.ext (inj x y hx hy (congrArg Prod.fst eq))
      (inj _ _ (bd_rev hx) (bd_rev hy) (congrArg Prod.snd eq))

def Stable (W : Walls V) (T : Act G V) := ∀ a D, W.has D → W.has (T.sets.go a D)
variable {T : Act G V}
def moved (st : W.Stable T) (a : G) (X : W.Node) : W.Node where
  take D := X.take (T.sets.go a⁻ D)
  valid D h := by simpa using st a _ (X.valid _ h)
  opposite D hd := X.opposite _ (st _ _ hd)
  meet D E h k := by
    obtain ⟨x,hx,kx⟩ := X.meet _ _ h k
    exact ⟨T.go a⁻ ⁻ x,hx,kx⟩
  finite y := by
    apply fin_inj (X.finite (T.go a⁻ y)) (T.sets.go a⁻)
    · rintro D ⟨hd,k⟩
      exact ⟨st _ _ hd,by rw [T.eval]; exact k⟩
    · exact fun D E _ _ => T.sets.inj _ D E

def action (st : W.Stable T) : Act G W.Node where
  go := moved st
  id X := ext fun A => by simp [moved,T.sets.id]
  mul a b X := ext fun A => by simp [moved,T.sets.mul]

theorem move_link (st : W.Stable T) (a : G) {X Y : W.Node} (h : W.link X Y) :
    W.link ((action st).go a X) ((action st).go a Y) := by
  obtain ⟨D,hd,k,u⟩ := h
  refine ⟨T.sets.go a D,by simpa [action,moved] using hd,by simpa [action,moved] using k,?_⟩
  intro E he
  have z := u (T.sets.go a⁻ E) he
  rcases z with e|e
  · exact .inl (by simpa using congrArg (T.sets.go a) e)
  · exact .inr (by simpa using congrArg (T.sets.go a) e)

def dual (st : W.Stable T) (v : V) : Symmetry G W.Node where
  toAct := action st
  adj := W.link
  conn := connected v
  auto a x y := by
    refine ⟨?_,move_link st a⟩
    intro h
    simpa using move_link st a⁻ (X := (action st).go a x) (Y := (action st).go a y) h

theorem point_go (st : W.Stable T) (g : G) (x : V) :
    W.point (T.go g x) = (action st).go g (W.point x) := by
  apply ext
  intro D
  have h : W.has (T.sets.go g⁻ D) ↔ W.has D :=
    ⟨fun t => by simpa using st g _ t,st _ _⟩
  change (W.has D ∧ D (T.go g x)) = (W.has (T.sets.go g⁻ D) ∧ D (T.go g⁻ ⁻ x))
  rw [inv_inv,propext h]

theorem half_go (st : W.Stable T) (a : G) (D : Cut V) :
    (action st).sets.go a (W.half D) = W.half (T.sets.go a D) := by
  funext X
  change X.take (T.sets.go a⁻ ⁻ D) = _
  rw [inv_inv]; rfl

end Walls
end Kropholler
