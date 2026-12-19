import Kropholler.Patterns
namespace Kropholler
open Orientation
variable {X : Type u} {Y : Type v} {p q r s : X → Prop}
abbrev FinS {X : Type u} := @FiniteSet X

theorem fin_sub (h : FiniteSet p) (a : ∀ x, q x → p x) : FiniteSet q := by
  obtain ⟨l,k⟩ := h
  exact ⟨l,fun x hx => k x (a x hx)⟩
theorem fin_add (h : FiniteSet p) (k : FiniteSet q) : FiniteSet (fun x => p x ∨ q x) := by
  obtain ⟨l,hl⟩ := h
  obtain ⟨m,hm⟩ := k
  exact ⟨l ++ m,fun x hx => List.mem_append.mpr (hx.imp (hl x) (hm x))⟩
theorem fin_image (h : FiniteSet p) (f : X → Y) :
    FiniteSet (fun y => ∃ x, p x ∧ f x = y) := by
  obtain ⟨l,hl⟩ := h
  exact ⟨l.map f,by rintro _ ⟨x,hx,rfl⟩; exact List.mem_map.mpr ⟨_,hl _ hx,rfl⟩⟩
theorem fin_inj {t : Y → Prop} (h : FiniteSet t) (f : X → Y)
    (hf : ∀ x, p x → t (f x)) (inj : ∀ x y, p x → p y → f x = f y → x = y) :
    FiniteSet p := by
  classical
  by_cases ex : ∃ x, p x
  · obtain ⟨x,hx⟩ := ex
    letI : Nonempty {a // p a} := ⟨⟨_,hx⟩⟩
    obtain ⟨l,hl⟩ := h
    obtain ⟨m,hm⟩ := finite_reps (fun a : {a // p a} => f a.val) l (fun a => hl _ (hf _ a.property))
    refine ⟨m.map Subtype.val,?_⟩
    intro a ha
    obtain ⟨b,hb,eq⟩ := hm ⟨a,ha⟩
    exact List.mem_map.mpr ⟨b,hb,inj _ _ b.property ha eq⟩
  · exact ⟨[],fun x hx => (ex ⟨x,hx⟩).elim⟩

theorem fin_bi (h : FiniteSet p) (t : X → Y → Prop) (k : ∀ x, p x → FiniteSet (t x)) :
    FiniteSet (fun y => ∃ x, p x ∧ t x y) := by
  classical
  obtain ⟨l,hl⟩ := h
  apply fin_sub (combine (l.filter fun x => decide (p x)) t
    (fun x hx => k _ (of_decide_eq_true (List.mem_filter.mp hx).2)))
  rintro y ⟨x,hx,v⟩
  exact ⟨x,List.mem_filter.mpr ⟨hl _ hx,decide_eq_true hx⟩,v⟩

theorem enumEx (h : FiniteSet p) : ∃ l : List X, l.Nodup ∧ ∀ x, x ∈ l ↔ p x := by
  obtain ⟨l,hl⟩ := h
  exact max_sample (bound_of_cover _ l hl)
open Classical in
noncomputable def cardS (p : X → Prop) := if h : FiniteSet p then (enumEx h).choose.length else 0
theorem cardList (h : FiniteSet p) :
    ∃ l : List X, l.Nodup ∧ (∀ x, x ∈ l ↔ p x) ∧ l.length = cardS p := by
  exact ⟨_,(enumEx h).choose_spec.1,(enumEx h).choose_spec.2,by simp [cardS,h]⟩
theorem cardBound (h : FiniteSet p) : Bound p (cardS p) := by
  obtain ⟨l,_,hl,e⟩ := cardList h
  rw [← e]; exact bound_of_cover _ l (fun x => (hl x).mpr)
theorem card_mono (h : FiniteSet q) (k : ∀ x, p x → q x) : cardS p ≤ cardS q := by
  obtain ⟨l,nd,hl,e⟩ := cardList (fin_sub h k)
  rw [← e]; exact cardBound h l nd (fun x hx => k _ ((hl _).mp hx))
theorem card_lt (h : FiniteSet q) (k : ∀ x, p x → q x) {x : X} (hx : q x) (hn : ¬ p x) :
    cardS p < cardS q := by
  obtain ⟨l,nd,hl,e⟩ := cardList (fin_sub h k)
  rw [← e]
  apply cardBound h (x::l) (List.nodup_cons.mpr ⟨fun a => hn ((hl _).mp a),nd⟩)
  intro y hy
  rcases List.mem_cons.mp hy with rfl|hy
  · exact hx
  · exact k _ ((hl _).mp hy)

theorem card_inj {t : Y → Prop} (h : FiniteSet t) (f : X → Y)
    (hf : ∀ x, p x → t (f x)) (inj : ∀ x y, f x = f y → x = y) :
    cardS p ≤ cardS t := by
  obtain ⟨l,nd,hl,e⟩ := cardList (fin_inj h f hf (fun x y _ _ => inj x y))
  rw [← e,← List.length_map f]
  apply cardBound h
  · exact List.pairwise_map.mpr (List.Pairwise.imp (fun {a b} ne eq => ne (inj a b eq)) nd)
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    exact hf x ((hl x).mp hx)

theorem union_card (a : FiniteSet p) (b : FiniteSet q) :
    cardS (fun x => p x ∨ q x) + cardS (fun x => p x ∧ q x) = cardS p + cardS q := by
  classical
  have split : ∀ (u v : X → Prop), FiniteSet u → cardS u =
      cardS (fun x => u x ∧ v x) + cardS (fun x => u x ∧ ¬ v x) := by
    intro u v h
    obtain ⟨l,nd,hl,el⟩ := cardList (fin_sub (q := fun x => u x ∧ v x) h (fun _ hx => hx.1))
    obtain ⟨m,md,hm,em⟩ := cardList (fin_sub (q := fun x => u x ∧ ¬ v x) h (fun _ hx => hx.1))
    have hd : ∀ x ∈ l, x ∉ m := fun x hx k => ((hm _).mp k).2 ((hl _).mp hx).2
    have le := two_samples (cardBound h) l m nd md (fun x hx => ((hl _).mp hx).1)
      (fun x hx => ((hm _).mp hx).1) hd
    obtain ⟨r,rd,hr,er⟩ := cardList h
    have ge := sample_le r (l++m) rd (by
      intro x hx
      have := (hr x).mp hx
      simp [hl,hm,this,Classical.em])
    rw [List.length_append] at ge
    omega
  have eq1 : (fun x => (p x ∨ q x) ∧ p x) = p := by funext x; apply propext; grind
  have eq2 : (fun x => (p x ∨ q x) ∧ ¬ p x) = (fun x => q x ∧ ¬ p x) := by funext x; apply propext; grind
  have eq3 : (fun x => q x ∧ p x) = (fun x => p x ∧ q x) := by funext x; exact propext and_comm
  have h := split _ p (fin_add a b)
  rw [eq1,eq2] at h
  have k := split _ p b
  rw [eq3] at k
  omega
end Kropholler
