import Kropholler.Basic

namespace Kropholler

/-- An action presented as a group of transformations, with no faithfulness requirement. -/
structure Moves (G : Type u) (X : Type v) where
  act : G → X → X
  one : G
  mul : G → G → G
  inv : G → G
  unit : ∀ x, act one x = x
  comp : ∀ a b x, act (mul a b) x = act a (act b x)
  undo : ∀ a x, act (inv a) (act a x) = x

namespace Moves
variable {G : Type u} {X : Type v} (T : Moves G X)

def Escapes (x : X) : Prop := ∀ l : List X, ∃ g, T.act g x ∉ l

/-- Neumann's lemma in permutation form. Each bad condition is a transporter
to a point, hence either empty or a coset of a point stabiliser. -/
theorem avoid (ms : List X) (inf : ∀ x ∈ ms, T.Escapes x) (ls : List X) :
    ∃ g, ∀ x ∈ ms, T.act g x ∉ ls := by
  classical
  induction ms generalizing ls with
  | nil => exact ⟨T.one, by simp⟩
  | cons m ms ih =>
    obtain ⟨k,hk⟩ := inf m (by simp) ls
    have aux : ∀ l, ∃ a, (∃ b, T.act b m = l) → T.act a l ∉ ls := by
      intro l
      by_cases h : ∃ b, T.act b m = l
      · obtain ⟨b,rfl⟩ := h
        exact ⟨T.mul k (T.inv b),fun _ => by rw [T.comp,T.undo]; exact hk⟩
      · exact ⟨T.one,fun e => (h e).elim⟩
    let f := fun l => Classical.choose (aux l)
    let bad := ls.flatMap (fun l => ls.map (T.act (T.inv (f l))))
    obtain ⟨g,hg⟩ := ih (fun x hx => inf x (by simp [hx])) (ls ++ bad)
    by_cases h : T.act g m ∈ ls
    · let a := f (T.act g m)
      refine ⟨T.mul a g, ?_⟩
      intro x hx
      rw [T.comp]
      rcases List.mem_cons.mp hx with rfl | hx
      · exact Classical.choose_spec (aux _) ⟨g,rfl⟩
      · intro he
        apply hg x hx
        apply List.mem_append.mpr
        right
        exact List.mem_flatMap.mpr ⟨_,h,List.mem_map.mpr ⟨_,he,T.undo a _⟩⟩
    · refine ⟨g,?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact h
      · exact fun he => hg x hx (List.mem_append.mpr (.inl he))

end Moves
end Kropholler
