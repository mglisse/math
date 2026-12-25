import Voronoi.PathScales.Growth

/-!
# Two scales per mark at a single exponential cost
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

theorem price (d : ℕ) (pc : 1 ≤ C) (K H : ℝ) :
    ∃ L, ∀ {a f : ℕ → ℕ}, Rate .height 0 a → Rate .height 1 f →
      ∃ g, Rate .height 1 g ∧ ∀ {S : Sample R3 (some d)}
        {γ : Type} [LinearOrder γ] [Fintype γ] {π₀ : γ → S.label} {name : S.label → S.label → γ}
        {w : Finset S.label → Finset γ} {P₀ : S.label → S.label → Prop},
        Copies.Names S.M π₀ name w → Fintype.card γ ≤ S.n^2 → TwoScales.Placed S C P₀ →
        Soft.Bottom S P₀ K →
        NamedPrice.ForPairs S name (fun e => ¬P₀ e.1 e.2) H (PathGrid.rank (levels S.n)) L
          (a (PathGrid.rank (levels S.n))) (f (PathGrid.rank (levels S.n))) →
        S.M.card ≤ (support S.M).card * g (levels S.n) := by
  obtain ⟨R,k,s⟩ := PathLengths.price d pc K H
  obtain ⟨L,u⟩ := growth d (zero_le_one.trans pc) k
  refine ⟨L,?_⟩
  intro a f v w
  obtain ⟨x,y,z,t,r⟩ := s L v w
  obtain ⟨g,b,c⟩ := u z t
  exact ⟨g,b,fun e m l p q => c e m l (r p q)⟩

end
end Voronoi.PathScales
