import Kropholler.Main
namespace Kropholler.V19
open Grp Orientation Cuts Walls Seed
local postfix:max "⁻" => Grp.inverse
variable {G : Type u} [Grp G] {V : Type v} {P H : Sub G}

def parity : List (Cut V) → Cut V
  | [] => fun _ => False
  | A::l => symmDiff A (parity l)

def boundedTight (R : Graph V) (n : Nat) (C : Cut V) :=
  ∃ m, m ≤ n ∧ Tight R m C

/-- The action-invariant instance of Theorem 4.3. Each undirected
edge contributes two ordered adjacent pairs to the boundary. -/
def DD (T : Symmetry G V) :=
  ∀ (n : Nat), 0 < n → ∃ F : Cut (Cut V),
    (∀ A, F A → F (compl A)) ∧
    (∀ g A, F A → F (T.sets.go g A)) ∧
    (∀ A B, F A → F B → ¬ crosses A B) ∧
    (∀ A, F A → boundedTight T.adj n A) ∧
    ∀ D, (∃ x, D x) → (∃ x, ¬ D x) → FiniteSet (bd T.adj D) → cardS (bd T.adj D) ≤ n →
      ∃ l, (∀ C ∈ l, F C) ∧ D = parity l

theorem chooseSide {J : Ideal V} (l : List (Cut V)) (p : Deep J (parity l)) :
    ∃ A ∈ l, Deep J A := by
  induction l with
  | nil => exact (p.1 J.none).elim
  | cons A l ih =>
    by_cases a : Deep J A
    · exact ⟨A,by simp,a⟩
    have aux : Deep J (parity l) := by
      by_cases q : J.small A
      · constructor
        · intro k; apply p.1; apply J.down (J.add q k)
          intro x; simp only [parity,symmDiff,union]; grind
        · intro k; apply p.2; apply J.down (J.add q k)
          intro x; simp only [parity,compl,symmDiff,union]; grind
      have r : J.small (compl A) := Classical.byContradiction fun k => a ⟨q,k⟩
      constructor
      · intro k; apply p.2; apply J.down (J.add r k)
        intro x; simp only [parity,compl,symmDiff,union]; grind
      · intro k; apply p.1; apply J.down (J.add r k)
        intro x; simp only [parity,compl,symmDiff,union]; grind
    obtain ⟨B,m,h⟩ := ih aux
    exact ⟨B,List.mem_cons_of_mem _ m,h⟩

theorem through {R : Graph V} (c : Conn R) (n : Nat) (e : Edge V) :
    FiniteSet (fun A => boundedTight R n A ∧ bd R A e) := by
  apply fin_sub (combine (List.range (n+1)) _ (fun m _ => tightAround c m e))
  rintro D ⟨⟨m,u,h⟩,k⟩
  exact ⟨m,List.mem_range.mpr (by omega),h,k⟩

theorem viaDD (T : Symmetry G V) (dd : DD T) (o : G → V)
    (eq : ∀ a b, o (a*b) = T.go a (o b))
    (fin : FiniteSet (fun v => ∃ h, h ∈ H ∧ o h = v))
    (edges : ∀ e : Edge V, T.adj e.1 e.2 → ∃ a, Comm (T.pairs.stab e) (conj a P))
    (J : Ideal V) (small : ∀ C, (dustIdeal P o).small C → J.small C)
    (D : Cut V) (deep : Deep J D) (f : FiniteSet (bd T.adj D)) :
    Nonempty (NestedData G V P H) := by
  let n := cardS (bd T.adj D)
  have pos : 0 < n := by
    obtain ⟨e,he⟩ := T.conn D deep.1.ex deep.2.ex
    have z := card_lt (p := fun _ => False) f (fun _ h => h.elim) he id
    exact Nat.lt_of_le_of_lt (Nat.zero_le _) z
  obtain ⟨F,co,inv,nest,tight,span⟩ := dd n pos
  obtain ⟨l,k,r⟩ := span D deep.1.ex deep.2.ex f (Nat.le_refl _)
  obtain ⟨A,m,a⟩ := chooseSide l (r ▸ deep)
  have fa := k A m
  have all : ∀ B, sides T.toAct A B → F B := by
    rintro B ⟨g,rfl|rfl⟩
    · exact inv g _ fa
    · exact co _ (inv g _ fa)
  have s : System T.toAct A := by
    refine ⟨⟨a.1.ex,a.2.ex⟩,?_⟩
    intro x y
    obtain ⟨u,v⟩ := path T.conn x y
    apply fin_sub (combine u _ (fun e _ => through T.conn n e))
    rintro B ⟨h,b⟩
    obtain ⟨e,t,j⟩ := v B b
    exact ⟨e,t,tight _ (all _ h),j⟩
  refine ⟨T.toAct,A,s,fun B C b c => nest _ _ (all B b) (all C c),o,eq,fin,
    ⟨fun p => a.1 (small _ p),fun p => a.2 (small _ p)⟩,?_⟩
  obtain ⟨e,he⟩ := T.conn A a.1.ex a.2.ex
  obtain ⟨g,t⟩ := edges e he.1
  obtain ⟨_,_,fA,_⟩ := tight _ fa
  refine ⟨g,Comm.chain ⟨cut_edge (T := T) fA he,?_⟩ t⟩
  apply T.toAct.sets.pre
  apply fin_sub (through T.conn n e)
  rintro _ ⟨b,h,rfl⟩
  refine ⟨tight _ (inv _ _ fa),?_⟩
  have z := (T.bound_go b _ _).mpr he
  rwa [T.toAct.pairs.mem.mp h] at z
end Kropholler.V19
