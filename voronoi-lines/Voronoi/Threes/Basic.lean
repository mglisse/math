import Voronoi.Threes.Cut

/-!
# Fixed choices of the length and gap parameters
-/

namespace Voronoi.Threes

open Finset Exponent Exponent.Count Nearest Budget Orders Short
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {S : Sample R3 χ} {P : Angles χ} {V : ℕ → Motion χ}
variable {q k b m h n : ℕ} {J K γ ρ η δ R H c C A B M : ℝ}
variable {x y f g : ℕ → ℕ} {u v : ℕ → ℕ → ℕ}
variable {T U W : Sample R3 χ → Prop}
attribute [local instance] Exposure.geometry
open Transverse ContactOrder Breadth Paths
variable {ε : ℝ} {D : ℕ}
open ShortPairs Needle

theorem lengths (n : ℕ) : Guard.Bound (χ:=χ) (Lengths.Rule n) (Tier.Rate .height 2) := by
  obtain ⟨f,s,y⟩ := Extents.count
  exact ⟨_,(Tier.Rate.const (Lengths.fee n)).mul s,fun S h => y S _ ⟨n,rfl,h⟩⟩

theorem gaps (b : 1 ≤ n) : Guard.Bound (χ:=χ) (Tilted.Rule n) (Tier.Rate .height 2) := by
  obtain ⟨f,s,y⟩ := Extents.gaps
  exact ⟨_,(Tier.Rate.const (Tilted.fee n)).mul s,fun S h => y S _ ⟨n,b,rfl,h⟩⟩

end
end Voronoi.Threes
