import Kropholler.Action
namespace Kropholler
open Grp Orientation Cuts
local postfix:max "⁻" => Grp.inverse
variable {G : Type u} [Grp G] {V : Type v} {P Q : Sub G} {B : Cut G}
def Dust (P : Sub G) (A : Cut G) :=
  ∃ l : List (G × G), ∀ x, A x → ∃ e ∈ l, e.1⁻ * x * e.2 ∈ P
def dustIdeal (P : Sub G) (o : G → V) : Ideal V where
  small A := Dust P (fun g => A (o g))
  none := ⟨[],by simp⟩
  down h sub := by
    obtain ⟨l,k⟩ := h
    exact ⟨l,fun x hx => k _ (sub _ hx)⟩
  add h k := by
    obtain ⟨l,a⟩ := h
    obtain ⟨m,b⟩ := k
    refine ⟨l++m,?_⟩
    rintro x (hx|hx)
    · obtain ⟨e,he,v⟩ := a _ hx
      exact ⟨_,List.mem_append.mpr (.inl he),v⟩
    · obtain ⟨e,he,v⟩ := b _ hx
      exact ⟨_,List.mem_append.mpr (.inr he),v⟩

theorem dust_of_fin {a : G} (le : Pre Q (conj a P)) (f : RelFin Q B) : Dust P B := by
  obtain ⟨l,h⟩ := f.virtual le
  refine ⟨l.map (fun g => (a,g⁻*a)),?_⟩
  intro x hx
  obtain ⟨g,hg,k⟩ := h _ hx
  change a⁻ * (x*g⁻) * a ∈ P at k
  exact ⟨_,List.mem_map.mpr ⟨_,hg,rfl⟩,by simpa [assoc] using k⟩

end Kropholler
