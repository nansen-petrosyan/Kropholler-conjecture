import Kropholler.Cuts
namespace Kropholler.Cuts
open Orientation
variable {V : Type u} {A B C : Cut V} {R : Graph V} {n : Nat}

structure Ideal (V : Type u) where
  small : Cut V → Prop
  none : small (fun _ => False)
  down : ∀ {A B}, small A → (∀ x, B x → A x) → small B
  add : ∀ {A B}, small A → small B → small (union A B)
variable {J : Ideal V}
def Big (J : Ideal V) (A : Cut V) := ¬ J.small A
def Deep (J : Ideal V) (A : Cut V) := Big J A ∧ Big J (compl A)
theorem Big.up (h : Big J A) (sub : ∀ x, A x → B x) : Big J B :=
  fun u => h (J.down u sub)
theorem Big.ex (h : Big J A) : ∃ x, A x := by
  exact Classical.byContradiction fun bad => h (J.down J.none (fun x hx => bad ⟨x,hx⟩))
theorem Big.one (h : Big J A) (B : Cut V) : Big J (inter A B) ∨ Big J (inter A (compl B)) := by
  classical
  apply Classical.byContradiction
  intro no
  apply h
  apply J.down (J.add (A := inter A B) (B := inter A (compl B))
    (Classical.byContradiction fun u => no (.inl u)) (Classical.byContradiction fun u => no (.inr u)))
  intro x hx; unfold union inter compl; grind

theorem opposite (a : Deep J A) (b : Deep J B) :
    (Big J (inter A B) ∧ Big J (inter (compl A) (compl B))) ∨
    (Big J (inter A (compl B)) ∧ Big J (inter (compl A) B)) := by
  have u := a.1.one B
  have v := a.2.one B
  have w := b.1.one A
  have z := b.2.one A
  have sw : ∀ X Y : Cut V, inter X Y = inter Y X := fun X Y => funext fun _ => propext and_comm
  rw [sw B A,sw B (compl A)] at w
  rw [sw (compl B) A,sw (compl B) (compl A)] at z
  grind

def LeastCut (R : Graph V) (J : Ideal V) (n : Nat) :=
  ∀ A, Deep J A → FiniteSet (bd R A) → n ≤ cardS (bd R A)
def Good (R : Graph V) (J : Ideal V) (n : Nat) (A : Cut V) :=
  Deep J A ∧ FiniteSet (bd R A) ∧ cardS (bd R A) = n

theorem Good.flipSide (h : Good R J n A) : Good R J n (compl A) := by
  simpa only [Good,Deep,cc,bd_not] using
    (show Deep J (compl A) ∧ FiniteSet (bd R A) ∧ cardS (bd R A) = n from
      ⟨⟨h.1.2,by rw [cc]; exact h.1.1⟩,h.2⟩)

theorem Good.tight (lo : LeastCut R J n) (a : Good R J n A) : Tight R n A := by
  classical
  refine ⟨a.2.1,a.2.2,?_⟩
  rintro B ⟨e,he⟩ sub f hf
  apply Classical.byContradiction
  intro no
  have aux : ∀ D : Cut V, Big J D → (∀ x, D x → A x) →
      (∀ i, bd R D i → bd R A i) → ∀ i, bd R A i → bd R D i := by
    intro D big inc k i hi
    have d : Deep J D := ⟨big,a.1.2.up (fun x hn hd => hn (inc x hd))⟩
    have bound := lo _ d (fin_sub a.2.1 k)
    exact Classical.byContradiction fun miss => Nat.not_lt_of_ge
      (show cardS (bd R A) ≤ cardS (bd R D) by rw [a.2.2]; exact bound)
      (card_lt a.2.1 k hi miss)
  have use : ∀ T : Cut V, bd R T = bd R B → Big J (inter A T) → False := by
    intro T eq h
    have k : ∀ i, bd R (inter A T) i → bd R A i := by
      rintro i ⟨r,d⟩
      by_cases v : T i.1 = T i.2
      · unfold inter at d; exact ⟨r,by grind⟩
      · apply sub; rw [← eq]; exact ⟨r,v⟩
    have all := aux _ h (fun _ hx => hx.1) k
    have full : ∀ D : Cut V, Big J (inter (compl A) D) → bd R D = bd R B →
        ∀ i, bd R A i → bd R (inter (compl A) D) i := by
      intro D big ed
      have k' : ∀ i, bd R (inter (compl A) D) i → bd R A i := by
        rintro i ⟨r,d⟩
        by_cases v : D i.1 = D i.2
        · unfold inter compl at d; exact ⟨r,by grind⟩
        · apply sub; rw [← ed]; exact ⟨r,v⟩
      have deep : Deep J (inter (compl A) D) :=
        ⟨big,a.1.1.up (fun x hx hn => hn.1 hx)⟩
      have bound := lo _ deep (fin_sub a.2.1 k')
      intro i hi
      exact Classical.byContradiction fun miss => Nat.not_lt_of_ge
        (show cardS (bd R A) ≤ cardS (bd R (inter (compl A) D)) by rw [a.2.2]; exact bound)
        (card_lt a.2.1 k' hi miss)
    rcases a.1.2.one T with z | z
    · have t := (all e (sub _ he)).2
      have u := (full _ z eq e (sub _ he)).2
      rw [← eq] at he
      have v := he.2
      simp only [inter,compl] at t u
      grind
    · have t := (all f hf).2
      have u := (full _ z (by rw [bd_not,eq]) f hf).2
      have v : T f.1 = T f.2 := Classical.byContradiction fun ne =>
        no (by rw [← eq]; exact ⟨hf.1,ne⟩)
      simp only [inter,compl] at t u
      grind
  exact (a.1.1.one B).elim (use _ rfl) (use _ (bd_not _ _))

theorem uncross (h : crosses A B) (t : crosses (inter A B) C) :
    crosses A C ∨ crosses B C := by
  classical
  obtain ⟨x,y,hx,hy,d⟩ := t.1
  have u : splits A C := ⟨x,y,hx.1,hy.1,d⟩
  have v : splits B C := ⟨x,y,hx.2,hy.2,d⟩
  obtain ⟨z,az,bz⟩ := four.mp h False False
  obtain ⟨p,q,hp,hq,neq⟩ := t.2
  have aux : ∀ w, ¬ inter A B w → C w ≠ C z → crosses A C ∨ crosses B C := by
    intro w hw ne
    by_cases aw : A w
    · exact .inr ⟨v,w,z,fun bw => hw ⟨aw,bw⟩,by simp [compl,bz],ne⟩
    · exact .inl ⟨u,w,z,aw,by simp [compl,az],ne⟩
  by_cases e : C p = C z
  · exact aux q hq (by grind)
  · exact aux p hp e

theorem uncrossTwo (t : crosses (inter A B) C)
    (u : crosses (inter (compl A) (compl B)) C) : crosses A C ∧ crosses B C := by
  obtain ⟨x,y,hx,hy,d⟩ := t.1
  obtain ⟨z,w,hz,hw,e⟩ := u.1
  exact ⟨⟨⟨x,y,hx.1,hy.1,d⟩,z,w,hz.1,hw.1,e⟩,⟨⟨x,y,hx.2,hy.2,d⟩,z,w,hz.2,hw.2,e⟩⟩

def rivals (R : Graph V) (J : Ideal V) (n : Nat) (A B : Cut V) :=
  Good R J n B ∧ crosses A B
theorem finiteRivals (h : Conn R) (lo : LeastCut R J n) (a : Good R J n A) :
    FiniteSet (rivals R J n A) :=
  fin_sub (tightCross h a.2.1 n) (fun _ k => ⟨k.1.tight lo,k.2⟩)

theorem submod (lo : LeastCut R J n) (a : Good R J n A) (b : Good R J n B)
    (i : Big J (inter A B)) (j : Big J (inter (compl A) (compl B))) :
    Good R J n (inter A B) ∧ Good R J n (inter (compl A) (compl B)) := by
  let C := inter A B
  let D := inter (compl A) (compl B)
  have u : Deep J C := ⟨i,a.1.2.up (fun _ hx k => hx k.1)⟩
  have v : Deep J D := ⟨j,a.1.1.up (fun _ hx k => k.1 hx)⟩
  have sub : ∀ e, bd R C e ∨ bd R D e → bd R A e ∨ bd R B e := by
    intro e
    simp only [C,D,bd,inter,compl]; grind
  have both : ∀ e, bd R C e ∧ bd R D e → bd R A e ∧ bd R B e := by
    intro e
    simp only [C,D,bd,inter,compl]; grind
  have f := fin_add a.2.1 b.2.1
  have fc := fin_sub (q := bd R C) f (fun e he => sub e (.inl he))
  have fd := fin_sub (q := bd R D) f (fun e he => sub e (.inr he))
  have fi : FiniteSet (fun e => bd R A e ∧ bd R B e) := fin_sub a.2.1 (fun _ h => h.1)
  have le := card_mono f sub
  have ge := card_mono fi both
  have x := union_card fc fd
  have y := union_card a.2.1 b.2.1
  have z := lo C u fc
  have t := lo D v fd
  have ha := a.2.2
  have hb := b.2.2
  exact ⟨⟨u,fc,by change cardS (bd R C) = n; omega⟩,⟨v,fd,by change cardS (bd R D) = n; omega⟩⟩

structure Best (R : Graph V) (J : Ideal V) (A : Cut V) : Prop where
  optimal : ∃ n, LeastCut R J n ∧ Good R J n A ∧
    ∀ B, Good R J n B → cardS (rivals R J n A) ≤ cardS (rivals R J n B)

theorem chooseBest (ex : ∃ A, Deep J A ∧ FiniteSet (bd R A)) : ∃ A, Best R J A := by
  obtain ⟨A,d,f⟩ := ex
  obtain ⟨n,⟨a,ha⟩,lo⟩ := least (p := fun n => ∃ B, Good R J n B) ⟨_,A,d,f,rfl⟩
  obtain ⟨m,⟨B,hb,e⟩,k⟩ := least (p := fun m => ∃ D, Good R J n D ∧ cardS (rivals R J n D) = m)
    ⟨_,a,ha,rfl⟩
  exact ⟨B,⟨n,fun D hd fd => lo _ ⟨D,hd,fd,rfl⟩,hb,
    fun D h => e.symm ▸ k _ ⟨D,h,rfl⟩⟩⟩

theorem optimalPair (h : Conn R) (lo : LeastCut R J n) (a : Good R J n A)
    (b : Good R J n B) (eq : cardS (rivals R J n A) = cardS (rivals R J n B))
    (opt : ∀ D, Good R J n D → cardS (rivals R J n A) ≤ cardS (rivals R J n D))
    (cr : crosses A B) (i : Big J (inter A B)) (j : Big J (inter (compl A) (compl B))) :
    False := by
  obtain ⟨c,d⟩ := submod lo a b i j
  let F := rivals R J n
  let C := inter A B
  let D := inter (compl A) (compl B)
  have sub : ∀ E, F C E ∨ F D E → F A E ∨ F B E := by
    intro E he
    have aux : Good R J n E → crosses A E ∨ crosses B E → F A E ∨ F B E :=
      fun g k => k.imp (fun t => ⟨g,t⟩) (fun t => ⟨g,t⟩)
    rcases he with k|k
    · exact aux k.1 (uncross cr k.2)
    · have v := uncross (A := compl A) (B := compl B) (by simpa using cr) k.2
      exact aux k.1 (by simpa using v)
  have both : ∀ E, F C E ∧ F D E → F A E ∧ F B E := by
    rintro E ⟨u,v⟩
    have k := uncrossTwo u.2 v.2
    exact ⟨⟨u.1,k.1⟩,⟨u.1,k.2⟩⟩
  have miss : ¬ (F C A ∨ F D A) := by
    rintro (⟨_,⟨x,y,hx,hy,e⟩,_⟩|⟨_,⟨x,y,hx,hy,e⟩,_⟩)
    · exact e (propext (iff_of_true hx.1 hy.1))
    · exact e (propext (iff_of_false hx.1 hy.1))
  have fa := finiteRivals h lo a
  have fb := finiteRivals h lo b
  have fc := finiteRivals h lo c
  have fd := finiteRivals h lo d
  have fi : FiniteSet (fun E => F A E ∧ F B E) := fin_sub fa (fun _ k => k.1)
  have lt := card_lt (fin_add fa fb) sub (x := A) (.inr ⟨a,sym cr⟩) miss
  have le := card_mono fi both
  have u := union_card fa fb
  have v := union_card fc fd
  have mc := opt _ c
  have md := opt _ d
  unfold F C D at *
  omega

theorem nested (h : Conn R) (a : Best R J A) (b : Best R J B) : ¬ crosses A B := by
  obtain ⟨⟨n,lo,ga,oa⟩⟩ := a
  obtain ⟨⟨m,ll,gb,ob⟩⟩ := b
  have eq : n = m := Nat.le_antisymm (gb.2.2 ▸ lo _ gb.1 gb.2.1) (ga.2.2 ▸ ll _ ga.1 ga.2.1)
  subst m
  have eq' := Nat.le_antisymm (oa B gb) (ob A ga)
  intro cr
  rcases opposite ga.1 gb.1 with ⟨u,v⟩|⟨u,v⟩
  · exact optimalPair h lo ga gb eq' oa cr u v
  · have e : rivals R J n (compl B) = rivals R J n B := by funext E; simp [rivals]
    exact optimalPair h lo ga gb.flipSide (by rw [e]; exact eq') oa (by simpa using cr) u (by simpa using v)

end Kropholler.Cuts
