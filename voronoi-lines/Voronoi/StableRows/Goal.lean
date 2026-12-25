import Voronoi.StableRows.Count

/-!
# The stable case of the last geometric reduction
-/

namespace Voronoi.StableRows

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {S : Sample R3 χ} {n k₀ m : ℕ} {ε : ℝ}
variable {I J₁ : Finset (Finset S.label)}
open Breadth Paths ShortPairs Tickets SpatialTree Voronoi.Plot
variable {p : Plot.Parameters χ} {f : Model S p} {g : Canopy.Net R3} {s : Scene f}
open Dial Batch Propagation Pointer Iris Pupil
variable {b : Frame R3} {h L₀ K₀ : ℕ} {u : ℕ → ℕ}
variable {q : Finset S.label → R3} {rep : Finset S.label → Finset S.label}
variable {a : Bool → Finset S.label → Tag g} {key : Finset S.label → Inset.Key s}
variable {t : Finset S.label → Tag g}

theorem goal (g₀ : Brace.Tools p) (space : Brace.Space m) (g₁ : Aperture.Excludes χ k₀)
    (x : Merger.Ready p m u) (n h : ℕ) :
    Goal p .stable h n (2 * u h * expense χ k₀ h n m * 4) := by
  intro S f s eq I K₀ c
  rw [←mul_assoc]
  apply (Pointer.aim s c.toData).pay
  rintro J j _ ⟨b,ε,y⟩
  exact (count g₀ space g₁ x eq (c.sub j) y).trans_eq (by ring)

end
end Voronoi.StableRows
