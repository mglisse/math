import Voronoi.AspectRows.Split

/-!
# Any one band for the transverse width divided by diameter
-/

namespace Voronoi.AspectRows

open Finset Exponent Exponent.Count Exponent.Nearest Tier Breadth Aspect
open scoped Classical
noncomputable section

variable {d n m b h L k q j : ℕ} {S : Sample R3 (some d)}
variable {a A B C D G H J R K c ε η τ θ : ℝ} {D₀ : DiameterRows.Scheme d}
variable {w : Finset S.label → ℝ} {tag : Breadth.Keys S q}
variable {P : Sample R3 (some d) → Prop}
variable {χ : Option ℕ}

theorem samples (χ : Option ℕ) (p : 0 < τ) :
    Guard.Bound (χ:=χ) (fun S => ∃ a : ℝ, 0 < a ∧ Band S τ a) (Rate .height 1) := by
  cases χ with
  | none =>
    obtain ⟨f,v,c⟩ := exposed 0 p
    exact ⟨f,v,fun S h => c (ContactOrder.recorded S) h⟩
  | some d => exact exposed d p

end
end Voronoi.AspectRows
