import Kropholler.Integrate
namespace Kropholler
open Grp Orientation Cuts Walls
local postfix:max "⁻" => Grp.inverse
variable {G : Type u} [Grp G] {V : Type v} {P Q H : Sub G}

namespace OneEdge
variable {T : Act G V} {x y : V} (h : OneEdge T x y H)
include h

theorem spread (C : Cut G) (idc : C 1)
    (xx : ∀ a b, T.go a x = T.go b x → C a → C b)
    (yy : ∀ a b, T.go a y = T.go b y → C a → C b)
    (xy : ∀ a b, T.go a x = T.go b y → (C a ↔ C b)) : ∀ a, C a := by
  let D := fun v => ∃ a, C a ∧ (T.go a x = v ∨ T.go a y = v)
  have l : ∀ b, D (T.go b x) ↔ C b := by
    intro b
    refine ⟨?_,fun p => ⟨b,p,.inl rfl⟩⟩
    rintro ⟨a,p,k|k⟩
    · exact xx _ _ k p
    · exact (xy _ _ k.symm).mpr p
  have r : ∀ b, D (T.go b y) ↔ C b := by
    intro b
    refine ⟨?_,fun p => ⟨b,p,.inr rfl⟩⟩
    rintro ⟨a,p,k|k⟩
    · exact (xy _ _ k).mp p
    · exact yy _ _ k p
  intro a
  exact (l a).mp (Eq.mp (h.connected D (fun b => propext ((l b).trans (r b).symm))
    (T.go 1 x) _) ((l 1).mpr idc))

omit h in
theorem diffMem {u : V} {a b : G} (e : T.go a u = T.go b u) : a⁻*b ∈ T.stab u := by
  rw [Act.mem,Act.mul,← e,Act.undo]

theorem two_generate (dis : ¬ ∃ t, T.go t x = y) (C : Cut G) (idc : C 1)
    (l : ∀ a k, k ∈ T.stab x → C a → C (a*k))
    (r : ∀ a k, k ∈ T.stab y → C a → C (a*k)) : ∀ a, C a := by
  apply h.spread C idc
  · intro a b e p; simpa using l a _ (diffMem e) p
  · intro a b e p; simpa using r a _ (diffMem e) p
  · intro a b e
    exact (dis ⟨b⁻*a,by rw [Act.mul,e,Act.undo]⟩).elim

theorem loop_generate {t : G} (ht : T.go t x = y) (C : Cut G) (idc : C 1)
    (l : ∀ a k, k ∈ T.stab x → C a → C (a*k))
    (r : ∀ a, C (a*t) ↔ C a) : ∀ a, C a := by
  have u : ∀ a b, T.go a x = T.go b x → C a → C b :=
    fun a b e p => by simpa using l a _ (diffMem e) p
  apply h.spread C idc u
  · intro a b e p
    exact (r b).mp (u (a*t) (b*t) (by rw [Act.mul,Act.mul,ht,e]) ((r a).mpr p))
  · intro a b e
    have k : T.go a x = T.go (b*t) x := by rw [Act.mul,ht,e]
    exact Iff.trans ⟨u _ _ k,u _ _ k.symm⟩ (r b)

theorem reverse : OneEdge T y x H := by
  obtain ⟨D,a,b,k⟩ := h.bridge
  refine ⟨fun C l => h.connected C (fun g => (l g).symm),
    ⟨compl D,b,fun p => p a,?_⟩,h.moving,h.elliptic⟩
  intro g ne
  exact And.symm (k g (fun e => ne (congrArg Not e.symm)))

theorem properEnds (dis : ¬ ∃ t, T.go t x = y) : ¬ Below (T.stab x) (T.stab y) := by
  intro sub
  apply h.moving y
  apply h.two_generate dis (fun a => T.go a y = y) (T.id _)
  · intro a k p u; rw [Act.mul,(T.mem.mp (sub k p)),u]
  · intro a k p u; rw [Act.mul,T.mem.mp p,u]
end OneEdge
end Kropholler
