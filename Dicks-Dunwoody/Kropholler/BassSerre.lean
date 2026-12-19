import Kropholler.Frames
namespace Kropholler
universe w
open Grp Orientation Cuts Walls
local postfix:max "⁻" => Grp.inverse
variable {G : Type u} [Grp G] {V : Type v} {P Q H : Sub G}

/-- Internal amalgam, characterised by generation and the pushout property. -/
def Amalgam (U W K : Sub G) :=
  K = meet U W ∧ ¬ Below U W ∧ ¬ Below W U ∧
  (∀ C : Cut G, C 1 → (∀ a k, k ∈ U → C a → C (a*k)) →
    (∀ a k, k ∈ W → C a → C (a*k)) → ∀ a, C a) ∧
  ∀ (M : Type w) [Grp M] (f r : G → M), OnSub U f → OnSub W r →
    (∀ k, k ∈ K → f k = r k) →
    UniqueHom (fun F => ExtendsOn F U f ∧ ExtendsOn F W r)

/-- Internal HNN extension, with edge embeddings k and t⁻¹kt. -/
def HNN (U K : Sub G) (t : G) :=
  t ∉ U ∧ K = meet U (conj t U) ∧
  (∀ C : Cut G, C 1 → (∀ a k, k ∈ U → C a → C (a*k)) →
    (∀ a, C (a*t) ↔ C a) → ∀ a, C a) ∧
  ∀ (M : Type w) [Grp M] (f : G → M) (s : M), OnSub U f →
    (∀ k, k ∈ K → f k * s = s * f (t⁻*k*t)) →
    UniqueHom (fun F => ExtendsOn F U f ∧ F t = s)

namespace OneEdge
variable {T : Act G V} {x y : V} (h : OneEdge T x y H)
theorem pair_eq : T.pairs.stab (x,y) = meet (T.stab x) (T.stab y) :=
  sub_ext fun _ => both
include h
theorem amalgam (dis : ¬ ∃ t, T.go t x = y) :
    Amalgam (T.stab x) (T.stab y) (T.pairs.stab (x,y)) := by
  have rev : ¬ ∃ t, T.go t y = x := by
    rintro ⟨t,k⟩
    exact dis ⟨t⁻,by rw [← k,Act.undo]⟩
  refine ⟨pair_eq,h.properEnds dis,h.reverse.properEnds rev,h.two_generate dis,?_⟩
  intro M inst f r hf hr agree
  obtain ⟨L,i,l⟩ := frame hf
  obtain ⟨R,_,u⟩ := frame hr
  have coh : ∀ a k, k ∈ T.pairs.stab (x,y) → L (a*k) * (R (a*k))⁻ = L a * (R a)⁻ := by
    intro a k hk
    obtain ⟨p,q⟩ := both.mp hk
    rw [l a k p,u a k q,agree k hk,inv_product,assoc,redo]
  obtain ⟨F,p,idF,z,j⟩ := h.glue L R i coh
  have a := lawRight l z
  have b := lawRight u j
  refine ⟨F,⟨idF,?_⟩,⟨agrees idF a,agrees idF b⟩,?_⟩
  · intro g
    apply h.two_generate dis (fun v => F (g*v) = F g * F v) (by simp [idF])
    · intro v k pk e
      rw [← assoc,a _ _ pk,a _ _ pk,e,assoc]
    · intro v k pk e
      rw [← assoc,b _ _ pk,b _ _ pk,e,assoc]
  · rintro N ⟨idN,n⟩ ⟨nf,nr⟩
    funext g
    refine h.two_generate dis (fun v => N v = F v) (idN.trans idF.symm) ?_ ?_ g
    · intro v k pk e; rw [n,e,nf k pk,a _ _ pk]
    · intro v k pk e; rw [n,e,nr k pk,b _ _ pk]

theorem hnn {t : G} (ht : T.go t x = y) :
    HNN (T.stab x) (T.pairs.stab (x,y)) t := by
  have sub : T.stab y = conj t (T.stab x) := by rw [← ht,T.stab_go]
  obtain ⟨D,v,w,_⟩ := h.bridge
  refine ⟨fun p => w (Eq.mp (congrArg D ((T.mem.mp p).symm.trans ht)) v),
    by rw [pair_eq,sub],h.loop_generate ht,?_⟩
  intro M inst f s hf comp
  obtain ⟨L,i,l⟩ := frame hf
  let R := fun g => L (g*t)*s⁻
  have coh : ∀ a k, k ∈ T.pairs.stab (x,y) → L (a*k) * (R (a*k))⁻ = L a * (R a)⁻ := by
    intro a k hk
    obtain ⟨p,q⟩ := both.mp hk
    rw [sub] at q
    have m : a*k*t = a*t*(t⁻*k*t) := by simp [assoc]
    simp only [R,l a k p,m,l (a*t) (t⁻*k*t) q,inv_product,inv_inv]
    rw [← assoc (L a * f k) s,assoc (L a) (f k),comp k hk]
    simp [assoc]
  obtain ⟨F,p,idF,z,j⟩ := h.glue L R i coh
  have a := lawRight l z
  have b : ∀ g, F (g*t) = F g * s := by
    intro g
    rw [z (g*t),T.mul,ht,j g]
    simp [R,assoc]
  refine ⟨F,⟨idF,?_⟩,⟨agrees idF a,by simpa [idF] using b 1⟩,?_⟩
  · intro g
    apply h.loop_generate ht (fun v => F (g*v) = F g * F v) (by simp [idF])
    · intro v k pk e
      rw [← assoc,a _ _ pk,a _ _ pk,e,assoc]
    · intro v
      rw [← assoc,b,b v,← assoc]
      exact ⟨fun e => by simpa using congrArg (fun z => z*s⁻) e,fun e => by rw [e]⟩
  · rintro N ⟨idN,n⟩ ⟨nf,ns⟩
    funext g
    refine h.loop_generate ht (fun v => N v = F v) (idN.trans idF.symm) ?_ ?_ g
    · intro v k pk e; rw [n,e,nf k pk,a _ _ pk]
    · intro v
      dsimp; rw [n,ns,b]
      exact ⟨fun e => by simpa using congrArg (fun z => z*s⁻) e,fun e => by rw [e]⟩
end OneEdge
end Kropholler
