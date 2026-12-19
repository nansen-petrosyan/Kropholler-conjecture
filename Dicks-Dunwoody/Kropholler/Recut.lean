import Kropholler.Restricted
namespace Kropholler
open Grp Orientation Seed
variable {G : Type u} [Grp G] {S : List G} {P H : Sub G} {B A : G → Prop}
local postfix:max "⁻" => Grp.inverse

def recut (X : (G → Prop) → Prop) (B : G → Prop) (x : G) :=
  chosen X (tr x⁻ B)

theorem recut_error {X : (G → Prop) → Prop} (v : Vertex (wallTest B) X)
    (conn : Connected S) (al : almost P B) (pr : proper P B) :
    RelFin P (symmDiff (recut X B) B) := by
  classical
  obtain ⟨s,_,y,h⟩ := conn B pr.nonempty.1 pr.nonempty.2
  obtain ⟨l,hl⟩ := v.1
  apply RelFin.pieces l (fun D x => tr x⁻ B = D)
  · intro D _
    by_cases ex : ∃ z, tr z⁻ B = D
    · obtain ⟨z,rfl⟩ := ex
      let t := z⁻*y
      have hy : delta s (tr z⁻ B) t := by rw [delta_tr]; simpa [tr,t] using h
      obtain ⟨fs,fin⟩ := al s
      refine ⟨fs.map (fun f => f*t⁻),?_⟩
      intro x hx
      rw [← hx,delta_tr] at hy
      obtain ⟨f,hf,k⟩ := fin _ hy
      exact ⟨_,List.mem_map.mpr ⟨_,hf,rfl⟩,by simpa [rc,assoc] using k⟩
    · exact ⟨[],fun x hx => (ex ⟨_,hx⟩).elim⟩
  · intro x hx
    have eq : tr x⁻ B 1 = B x := by simp [tr]
    refine ⟨_,hl _ ?_,rfl⟩
    unfold symmDiff recut chosen at hx
    rw [eq] at hx
    grind

theorem near_proper (h : RelFin P (symmDiff A B)) (pr : proper P B) : proper P A := by
  constructor
  · intro f
    apply pr.1
    apply (h.join f).sub
    intro x; unfold union symmDiff; grind
  · intro f
    apply pr.2
    apply (h.join f).sub
    intro x; unfold union symmDiff; grind

theorem chosen_compl {X : (G → Prop) → Prop} {D : G → Prop}
    (v : Vertex (wallTest B) X) (d : WallSide B D) :
    chosen X (compl D) ↔ ¬ chosen X D := by
  have c : WallSide B (compl D) := by
    obtain ⟨g,h⟩ := d
    refine ⟨g,?_⟩
    rcases h with rfl | rfl
    · exact .inr rfl
    · exact .inl (by funext x; simp [compl])
  obtain ⟨x,h,k⟩ := (v.2 _ _).2 d c
  exact k.symm.trans (not_congr h)

end Kropholler
