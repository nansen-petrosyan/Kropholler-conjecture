import Kropholler.MainDD
namespace Kropholler.V19
open Grp Orientation Cuts Walls Seed
local postfix:max "⁻" => Grp.inverse
variable {G : Type u} [Grp G] {V : Type v} {P H : Sub G}

universe w
/-- A single representative of each boundary edge, directed outwards. -/
def out (R : Graph V) (A : Cut V) (e : Edge V) := R e.1 e.2 ∧ A e.1 ∧ ¬ A e.2
def connectedSide (R : Graph V) (A : Cut V) :=
  ∀ B, splits A B → ∃ e, bd R B e ∧ A e.1 ∧ A e.2
def graphAuto (R : Graph V) (a : V → V) :=
  (∃ b : V → V, (∀ v, a (b v) = v) ∧ ∀ v, b (a v) = v) ∧
  ∀ x y, R (a x) (a y) ↔ R x y

/-- Theorem 4.3 as a proposition. A family lists both sides of each cut. -/
def Theorem43 :=
  ∀ (V : Type u) (R : Graph V), Conn R → (∀ x, ¬ R x x) →
    (∀ x y, R x y → R y x) → ∀ n : Nat, 0 < n →
    ∃ F : Cut (Cut V),
      (∀ A, F A → F (compl A)) ∧
      (∀ a, graphAuto R a → ∀ A, F A → F (fun x => A (a x))) ∧
      (∀ A B, F A → F B → ¬ crosses A B) ∧
      (∀ A, F A → (∃ x, A x) ∧ (∃ x, ¬ A x) ∧
        connectedSide R A ∧ connectedSide R (compl A) ∧ FiniteSet (out R A) ∧ cardS (out R A) ≤ n) ∧
      ∀ D, (∃ x, D x) → (∃ x, ¬ D x) → FiniteSet (out R D) → cardS (out R D) ≤ n →
        ∃ l, (∀ C ∈ l, F C) ∧ D = parity l

theorem tightMinimal {R : Graph V} {A : Cut V}
    (p : connectedSide R A) (q : connectedSide R (compl A)) : Minimal R A := by
  rintro B ⟨t,h,k⟩ sub e ⟨a,b⟩
  have const : ∀ C, same A C → connectedSide R C → ∀ x y, C x → C y → B x = B y := by
    intro C co m x y i j
    apply Classical.byContradiction; intro ne
    obtain ⟨f,d,u,v⟩ := m B ⟨x,y,i,j,ne⟩
    have z := (sub _ d).2
    rcases co with rfl|rfl
    · exact z (propext (iff_of_true u v))
    · exact z (propext (iff_of_false u v))
  have l := const A (.inl rfl) p
  have r := const (compl A) (.inr rfl) q
  have d := (sub t ⟨h,k⟩).2
  simp only [compl] at r
  refine ⟨a,?_⟩
  intro eq
  have all : ∀ x, B x = B e.1 := by
    intro x
    by_cases i : A e.1
    · by_cases j : A x
      · exact l x _ j i
      exact (r x _ j (fun m => b (propext (iff_of_true i m)))).trans eq.symm
    by_cases j : A x
    · have u : A e.2 := Classical.byContradiction fun m => b (propext (iff_of_false i m))
      exact (l x _ j u).trans eq.symm
    exact r x _ j i
  exact k ((all _).trans (all _).symm)

theorem countBoth {R : Graph V} {A : Cut V} (symm : ∀ x y, R x y → R y x)
    (p : FiniteSet (out R A)) :
    FiniteSet (bd R A) ∧ cardS (bd R A) = 2 * cardS (out R A) := by
  have swap : ∀ x y : Edge V, x.swap = y.swap → x = y :=
    fun _ _ h => by simpa using congrArg Prod.swap h
  have f : ∀ e, out R (compl A) e → out R A e.swap := by
    rintro e ⟨u,v,w⟩; exact ⟨symm _ _ u,Classical.byContradiction w,v⟩
  have g : ∀ e, out R A e → out R (compl A) e.swap := by
    rintro e ⟨u,v,w⟩; exact ⟨symm _ _ u,w,fun t => t v⟩
  have q := fin_inj p Prod.swap f (fun x y _ _ => swap x y)
  have eq := Nat.le_antisymm (card_inj p Prod.swap f swap) (card_inj q Prod.swap g swap)
  have un : (fun e => out R A e ∨ out R (compl A) e) = bd R A := by
    funext e; simp only [out,compl,bd]; grind
  have z : cardS (fun e => out R A e ∧ out R (compl A) e) = 0 := by
    obtain ⟨l,_,m,k⟩ := cardList (fin_sub (q := fun e => out R A e ∧ out R (compl A) e)
      p (fun _ j => j.1))
    have nil : l = [] := by
      cases l with
      | nil => rfl
      | cons e t =>
        have h := (m e).mp (by simp)
        exact (h.2.2.1 h.1.2.1).elim
    rw [← k,nil]; rfl
  have u := union_card p q
  rw [un,z,eq] at u
  exact ⟨un ▸ fin_add p q,by omega⟩

theorem specialise43 (dd : Theorem43.{u}) : DicksDunwoody G := by
  intro V T ir sy n pos
  have convert : ∀ D, FiniteSet (bd T.adj D) → cardS (bd T.adj D) ≤ n →
      FiniteSet (out T.adj D) ∧ cardS (out T.adj D) ≤ n/2 := by
    intro D f k
    have p : FiniteSet (out T.adj D) :=
      fin_sub f (fun _ j => ⟨j.1,fun e => j.2.2 (Eq.mp e j.2.1)⟩)
    have z := (countBoth sy p).2
    exact ⟨p,by omega⟩
  by_cases small : n/2 = 0
  · refine ⟨fun _ => False,by simp,by simp,by simp,by simp,?_⟩
    intro D a b f k
    obtain ⟨_,h⟩ := T.conn D a b
    have t := (countBoth sy (convert D f k).1).2
    have j := card_lt (p := fun _ => False) f (fun _ u => u.elim) h id
    omega
  obtain ⟨F,c,i,m,t,z⟩ := dd V T.adj T.conn ir sy (n/2) (by omega)
  refine ⟨F,c,fun g => i (T.go g⁻) ⟨⟨T.go g,T.toAct.undo g,T.toAct.redo g⟩,T.auto g⁻⟩,m,?_,?_⟩
  · intro A h
    obtain ⟨_,_,p,q,f,k⟩ := t A h
    obtain ⟨r,e⟩ := countBoth sy f
    exact ⟨_,show cardS (bd T.adj A) ≤ n by omega,r,rfl,tightMinimal p q⟩
  · intro D a b f k
    exact z D a b (convert D f k).1 (convert D f k).2

theorem theorem13 (dd : Theorem43.{u}) (S : List G) (gen : Generates S)
    (H : Sub G) (A : G → Prop) (le : leftInv H A) (ri : rightInv H A)
    (al : almost H A) (pr : proper H A) :
    ∃ K L, Splitting.{w} H K ∧ Intersection H L ∧ Comm K L :=
  mainTheorem (specialise43 dd) S gen H A le ri al pr

theorem corollary45 (dd : Theorem43.{u}) (S : List G) (gen : Generates S)
    (H : Sub G) (A : G → Prop) (ri : rightInv H A) (al : almost H A) (pr : proper H A) :
    ∃ K P, Splitting.{w} H K ∧ Below P H ∧ Comm K P :=
  kropholler (specialise43 dd) S gen H A ri al pr
end Kropholler.V19
