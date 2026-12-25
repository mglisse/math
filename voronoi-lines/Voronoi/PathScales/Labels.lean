import Voronoi.PathScales.Cost

/-!
# Using the two fields of auxiliary names
-/

namespace Voronoi.PathScales

open Finset Exponent Exponent.Count Nearest Budget Orders Short Tier
open scoped Classical
noncomputable section

variable {d n m b h L J k q j : ℕ} {S : Sample R3 (some d)}
variable {C K G H R : ℝ} {a f g : ℕ → ℕ}
variable {γ : Type} {name : S.label → S.label → γ} {π₀ : γ → S.label}
variable {P₀ : S.label → S.label → Prop} {marks : Finset S.label → Finset γ}
variable {S₀ : Finset R3} {p : SpatialTree.Levels S₀} {u v : ↥S.M → SpatialTree.Node p}

variable {P : Sample R3 (some d) → Prop}

theorem fields (pc : 1 ≤ C) (pr : 0 < R) (sub : NamedPrice.Hereditary P)
    (test : ∀ L, ∃ a f, Rate .height 0 a ∧ Rate .height 1 f ∧
      ∀ h, ∀ {S : Sample R3 (some d)}, P S →
        ∀ {γ : Type} {name : S.label → S.label → γ}, StarInputs.Keys S name R →
          ∃ P₀, TwoScales.Placed S C P₀ ∧ Soft.Bottom S P₀ K ∧
            NamedPrice.ForPairs S name (fun e => ¬P₀ e.1 e.2) H h L (a h) (f h)) :
    Guard.Bound P (Rate .height 1) := by
  obtain ⟨L,u⟩ := price d pc K H
  obtain ⟨a,f,v,w,t⟩ := test L
  obtain ⟨g,b,c⟩ := u v w
  refine NamedPrice.fields pr sub ⟨g,b,?_⟩
  rintro S ⟨p,κ,i,j,π₀,name,q,names,rank,z⟩
  obtain ⟨P₀,l,m,r⟩ := t (PathGrid.rank (levels S.n)) p z
  exact c names rank l m r

end
end Voronoi.PathScales
