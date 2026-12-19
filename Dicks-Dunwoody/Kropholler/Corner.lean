import Kropholler.Relative
namespace Kropholler
open Grp
variable {G : Type u} [Grp G] {P Q H : Sub G} {A B D E : G → Prop} {g : G}
local postfix:max "⁻" => Grp.inverse

structure Admissible (H : Sub G) (A : G → Prop) (P : Sub G) (B : G → Prop) : Prop where
  le : Below P H
  alg : Algebra A B
  left : leftInv P B
  prop : proper P B
  ai : almost P B

theorem Admissible.flip (h : Admissible H A P B) : Admissible H A P (compl B) :=
  ⟨h.le,.neg h.alg,fun p hp x => not_congr (h.left p hp x),proper_compl h.prop,
    fun s => by rw [delta_compl]; exact h.ai s⟩

theorem Admissible.right (h : Admissible H A P B) (ri : rightInv H A) :
    rightInv P B := fun x p hp => h.alg.right ri x p (h.le p hp)

theorem Admissible.other (h : Admissible H A P B) (s : side B D) : Admissible H A P D := by
  rcases s with rfl | rfl
  · exact h
  · exact h.flip

theorem firstTerm (al : almost Q E) (avoid : ∀ p, p ∈ P → ¬ E p)
    (s : G) (ai : almost P D) : RelFin (meet P Q) (inter (delta s D) E) := by
  apply RelFin.both ((ai s).sub (fun _ h => h.1))
  obtain ⟨l,hl⟩ := ai s
  apply RelFin.pieces l (fun f x => delta f E (x*f⁻)) (fun f _ => (al f).right f)
  intro x hx
  obtain ⟨f,hf,hit⟩ := hl x hx.1
  exact ⟨_,hf,fun eq => avoid _ hit (eq.mpr (by simpa using hx.2))⟩

theorem secondTerm (al : almost (conj g P) E)
    (avoid : ∀ p, p ∈ P → ¬ D (g*p)) (s : G) (ai : almost P D) :
    RelFin P (inter (delta s E) (fun x => D (x*s))) := by
  obtain ⟨l,hl⟩ := al s
  apply RelFin.pieces (l.map fun f => g⁻ * f) (fun f x => delta (f*s) D (x*f⁻)) (fun f _ => (ai (f*s)).right f)
  intro x hx
  obtain ⟨f,hf,hit⟩ := hl x hx.1
  change g⁻ * (x*f⁻) * g ∈ P at hit
  refine ⟨g⁻ * f,List.mem_map.mpr ⟨_,hf,rfl⟩,?_⟩
  intro eq
  have h := eq.mpr (by rw [← assoc,redoR]; exact hx.2)
  apply avoid _ hit
  simpa [assoc] using h

theorem cornerAI (h : Admissible H A P D) (ri : rightInv H A)
    (k : Admissible H A P E) (g : G) (he : ¬ tr g E 1)
    (extra : ¬ D g ∨ Pre (conj g P) P) :
    almost (meet P (conj g P)) (inter D (tr g E)) := by
  have al := almost_tr k.ai g
  have miss : ∀ p, p ∈ P → ¬ tr g E p := by
    intro p hp h'
    apply he
    simpa [tr] using (k.right ri _ _ hp).mp (show E (g⁻ * p) from h')
  intro s
  have first := firstTerm al miss s h.ai
  have fin : RelFin (conj g P) (inter (delta s (tr g E)) (fun x => D (x*s))) :=
    (al s).sub (fun _ e => e.1)
  have snd : RelFin P (inter (delta s (tr g E)) (fun x => D (x*s))) := by
    rcases extra with bad | pr
    · exact secondTerm al (fun p hp e => bad ((h.right ri _ _ hp).mp e)) s h.ai
    · exact fin.virtual pr
  apply (first.join (snd.both fin)).sub
  intro x
  simp only [delta,union,inter]
  grind

theorem cornerAdm (h : Admissible H A P D) (ri : rightInv H A)
    (k : Admissible H A P E) (g : G) (he : ¬ tr g E 1)
    (extra : ¬ D g ∨ Pre (conj g P) P)
    (large : ¬ RelFin (meet P (conj g P)) (inter D (tr g E))) :
    Admissible H A (meet P (conj g P)) (inter D (tr g E)) := by
  refine ⟨fun x hx => h.le _ hx.1,.cap h.alg (k.alg.translate g),?_,
    ⟨large,?_⟩,cornerAI h ri k g he extra⟩
  · intro x hx z
    exact and_congr (h.left _ hx.1 _) (left_tr k.left g _ hx.2 z)
  · intro fin
    apply (proper_tr k.prop g).2
    exact (fin.change (Q := conj g P) (fun _ hx => hx.2)).sub (fun _ hn hh => hn hh.2)

end Kropholler
