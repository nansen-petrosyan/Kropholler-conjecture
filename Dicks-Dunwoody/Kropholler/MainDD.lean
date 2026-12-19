import Kropholler.FullU
namespace Kropholler.V19
open Grp Orientation Cuts Walls Seed
local postfix:max "⁻" => Grp.inverse
variable {G : Type u} [Grp G] {V : Type v} {P H : Sub G}

universe w
theorem fromU (dd : DicksDunwoody G) {S : List G} (gen : Generates S)
    {B : Cut G} {cs : List (Seed P B)}
    (le : leftInv P B) (ai : almost P B) (pr : proper P B) (ri : rightInv H B)
    (X : U cs) (h : FiniteOrbit (leftMoves H) X.val)
    (fin : FiniteSet (fun E => (∃ g, E = tr g B) ∧ Full cs B E)) :
    ∃ K, TreeSplitting H K ∧ Comm K P := by
  have r := near_proper (recut_error X.property.1 gen.connected ai pr) pr
  apply dualTree dd (systemU cs le ai X r) X _ (stabiliserU cs le ai gen pr X r) _
    (orbitU cs le ai X ri h) (crossesU cs le ai fin)
  · intro p hp
    rw [Act.mem,restrictMove,tr_fixed le hp]
  · rwa [traceEq]

/-- Theorem 1.3, conditional on the action-invariant form of Theorem 4.3. -/
theorem mainTheorem (dd : DicksDunwoody G) (S : List G) (gen : Generates S)
    (H : Sub G) (A : G → Prop) (le : leftInv H A) (ri : rightInv H A)
    (al : almost H A) (pr : proper H A) :
    ∃ K L, Splitting.{w} H K ∧ Intersection H L ∧ Comm K L := by
  obtain ⟨P,B,cs,adm,rb,⟨L,i,c⟩,_,⟨X,h,o⟩,fin⟩ := restricted S gen H A le ri al pr
  obtain ⟨K,t,k⟩ := fromU dd gen adm.left adm.ai adm.prop rb (cs := cs) ⟨X,h⟩ o fin
  exact ⟨K,L,bassSerre t,i,k.chain c⟩

/-- Corollary 4.5, retaining the original H throughout the construction. -/
theorem kropholler (dd : DicksDunwoody G) (S : List G) (gen : Generates S)
    (H : Sub G) (A : G → Prop) (ri : rightInv H A) (al : almost H A) (pr : proper H A) :
    ∃ K P, Splitting.{w} H K ∧ Below P H ∧ Comm K P := by
  obtain ⟨L,C,sub,le,rh,ac,pc⟩ := dunwoodyRoller S gen H A ri al pr
  have rl : rightInv L C := fun x k hk => rh x k (sub k hk)
  obtain ⟨P,B,adm,_,sm,_⟩ := reduction S gen L C le rl ac pc
  obtain ⟨cs,fin⟩ := survivors gen adm rl sm
  have rb := adm.alg.right rh
  obtain ⟨X,h,o⟩ := Seed.eliminate cs adm.left adm.ai rb (adm.right rl)
  obtain ⟨K,t,k⟩ := fromU dd gen adm.left adm.ai adm.prop rb (cs := cs) ⟨X,h⟩ o fin
  exact ⟨K,P,bassSerre t,fun p hp => sub _ (adm.le p hp),k⟩
end Kropholler.V19
