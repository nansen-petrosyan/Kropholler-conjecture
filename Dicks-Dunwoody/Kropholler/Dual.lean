import Kropholler.Dust
namespace Kropholler
open Orientation Cuts
structure Walls (V : Type u) where
  has : Cut V → Prop
  co : ∀ A, has A → has (compl A)
  non : ∀ A, has A → ∃ x, A x
  finite : ∀ x y, FiniteSet (fun A => has A ∧ A x ≠ A y)
namespace Walls
variable {V : Type u} (W : Walls V)
structure Node (W : Walls V) where
  take : Cut (Cut V)
  valid : ∀ A, take A → W.has A
  opposite : ∀ A, W.has A → (take (compl A) ↔ ¬ take A)
  meet : ∀ A B, take A → take B → ∃ x, A x ∧ B x
  finite : ∀ x, FiniteSet (fun A => W.has A ∧ take A ≠ A x)
def point (x : V) : W.Node where
  take A := W.has A ∧ A x
  valid _ h := h.1
  opposite A h := by simp [compl,h,W.co A h]
  meet _ _ h k := ⟨_,h.2,k.2⟩
  finite y := fin_sub (W.finite x y) (by rintro A ⟨a,b⟩; exact ⟨a,by simpa [a] using b⟩)
def same (A B : Cut V) := B = A ∨ B = compl A
def link (X Y : W.Node) := ∃ A, X.take A ∧ ¬ Y.take A ∧
  ∀ B, X.take B ≠ Y.take B → same A B
def half (A : Cut V) : Cut W.Node := fun X => X.take A
variable {W} {X Y : W.Node} {A B : Cut V}

theorem ext (e : ∀ D, X.take D = Y.take D) : X = Y := by
  cases X; cases Y; congr; exact funext e

theorem valid_diff (h : X.take A ≠ Y.take A) : W.has A := by
  by_cases a : X.take A
  · exact X.valid _ a
  exact Y.valid _ (by grind)
theorem co_diff (h : X.take A ≠ Y.take A) : X.take (compl A) ≠ Y.take (compl A) := by
  have u := X.opposite A (valid_diff h)
  have v := Y.opposite A (valid_diff h)
  grind
theorem link_sym (h : W.link X Y) : W.link Y X := by
  obtain ⟨A,x,y,k⟩ := h
  have a := X.valid A x
  refine ⟨compl A,(Y.opposite _ a).mpr y,fun t => (X.opposite _ a).mp t x,?_⟩
  intro B d
  unfold same; rw [cc]
  exact (k B (Ne.symm d)).symm
theorem link_flip (h : W.link X Y) (d : X.take A ≠ Y.take A)
    (k : X.take B ≠ Y.take B) : same A B := by
  obtain ⟨C,_,_,u⟩ := h
  rcases u A d with rfl|rfl
  · exact u B k
  · unfold same; rw [cc]; exact (u B k).symm

theorem finite_diff (X Y : W.Node) (x : V) :
    FiniteSet (fun A => X.take A ∧ ¬ Y.take A) := by
  apply fin_sub (fin_add (X.finite x) (Y.finite x))
  rintro A ⟨h,k⟩
  have := X.valid A h
  grind

theorem can_flip (x : V) (d : X ≠ Y) :
    ∃ A, X.take A ∧ ¬ Y.take A ∧ ∀ B, X.take B → B ≠ A → ∃ z, ¬ A z ∧ B z := by
  classical
  let p := fun A => X.take A ∧ ¬ Y.take A
  have ex : ∃ A, p A := by
    apply Classical.byContradiction
    intro no
    apply d
    apply ext
    intro A
    apply propext
    constructor
    · exact fun h => Classical.byContradiction (fun k => no ⟨_,h,k⟩)
    · intro h
      have a := Y.valid _ h
      exact Classical.byContradiction fun k => no
        ⟨_,(X.opposite _ a).mpr k,fun t => (Y.opposite _ a).mp t h⟩
  let below := fun (A : Cut V) B => p B ∧ ∀ z, B z → A z
  have fin : ∀ A : Cut V, FiniteSet (below A) :=
    fun _ => fin_sub (finite_diff X Y x) (fun _ h => h.1)
  obtain ⟨C,hc⟩ := ex
  obtain ⟨n,⟨A,⟨hx,hy⟩,eq⟩,lo⟩ := least (p := fun n => ∃ A, p A ∧ cardS (below A) = n)
    ⟨_,C,hc,rfl⟩
  refine ⟨A,hx,hy,?_⟩
  intro B hb ne
  apply Classical.byContradiction
  intro no
  have le : ∀ z, B z → A z := fun z hz => Classical.byContradiction fun k => no ⟨z,k,hz⟩
  have b : p B := by
    refine ⟨hb,?_⟩
    intro t
    obtain ⟨z,l,r⟩ := Y.meet _ _ t ((Y.opposite A (X.valid _ hx)).mpr hy)
    exact r (le z l)
  have lt := card_lt (p := below B) (fin A)
    (fun _ h => ⟨h.1,fun z k => le z (h.2 z k)⟩) (x := A)
    ⟨⟨hx,hy⟩,fun _ h => h⟩ (fun h => ne (funext fun z => propext ⟨le z,h.2 z⟩))
  have := lo _ ⟨B,b,rfl⟩
  omega

theorem step (x : V) (d : X ≠ Y) : ∃ Z, W.link X Z ∧
    cardS (fun B => Z.take B ∧ ¬ Y.take B) < cardS (fun B => X.take B ∧ ¬ Y.take B) := by
  classical
  obtain ⟨A,hx,hy,ok⟩ := can_flip x d
  have a := X.valid _ hx
  have c := W.co _ a
  have nx : ¬ X.take (compl A) := fun h => (X.opposite _ a).mp h hx
  have yes := (Y.opposite _ a).mpr hy
  let F := fun B => B = compl A ∨ (X.take B ∧ B ≠ A)
  have ne : A ≠ compl A := fun e => nx (e ▸ hx)
  have rem : ∀ B, F B ≠ X.take B → same A B := by
    intro B
    unfold F same; grind
  have op : ∀ B, W.has B → (F (compl B) ↔ ¬ F B) := by
    intro B hb
    by_cases k : B = A
    · subst B; simp [F,ne]
    by_cases t : B = compl A
    · subst B; simp [F,ne]
    have u : compl B ≠ A := fun z => t (by simpa using congrArg compl z)
    have v : compl B ≠ compl A := fun z => k (by simpa using congrArg compl z)
    simp [F,k,t,u,v,X.opposite _ hb]
  have m : ∀ B C, F B → F C → ∃ z, B z ∧ C z := by
    rintro B C (rfl|⟨b,n⟩) (rfl|⟨k,t⟩)
    · obtain ⟨z,h⟩ := W.non _ c; exact ⟨z,h,h⟩
    · exact ok _ k t
    · obtain ⟨z,h,u⟩ := ok _ b n; exact ⟨z,u,h⟩
    · exact X.meet _ _ b k
  have f : ∀ y, FiniteSet (fun B => W.has B ∧ F B ≠ B y) := by
    intro y
    have s : FiniteSet (same A) := ⟨[A,compl A],by simp [same]⟩
    apply fin_sub (fin_add s (X.finite y))
    rintro B ⟨hb,k⟩
    by_cases t : F B = X.take B
    · exact .inr ⟨hb,t ▸ k⟩
    exact .inl (rem B t)
  let Z : W.Node := ⟨F,by rintro B (rfl|⟨h,_⟩); exact c; exact X.valid _ h,op,m,f⟩
  have z : ¬ Z.take A := by change ¬ F A; simp [F,ne]
  refine ⟨Z,⟨A,hx,z,fun B k => rem B (Ne.symm k)⟩,?_⟩
  apply card_lt (finite_diff X Y x) _ (x := A) ⟨hx,hy⟩ (fun h => z h.1)
  rintro B ⟨(rfl|⟨h,_⟩),t⟩
  · contradiction
  exact ⟨h,t⟩

theorem connected (x : V) : Conn W.link := by
  rintro C ⟨X,hx⟩ ⟨Y,hy⟩
  let size := fun Z : W.Node => cardS (fun B => Z.take B ∧ ¬ Y.take B)
  obtain ⟨n,⟨Z,hz,e⟩,lo⟩ := least (p := fun n => ∃ Z, C Z ∧ size Z = n) ⟨_,X,hx,rfl⟩
  obtain ⟨U,k,lt⟩ := step x (show Z ≠ Y from fun eq => hy (eq ▸ hz))
  have neg : ¬ C U := fun hu => Nat.not_le_of_gt (show size U < n by rw [← e]; exact lt)
    (lo _ ⟨U,hu,rfl⟩)
  exact ⟨(Z,U),k,fun eq => neg (Eq.mp eq hz)⟩
end Walls
end Kropholler
