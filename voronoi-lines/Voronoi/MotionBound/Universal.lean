import Voronoi.MotionBound.Price

/-!
# Using a size-dependent bound in the common motion interface
-/

namespace Voronoi.MotionBound

open Finset Tier Towers
open scoped Classical
noncomputable section

variable {d n m k n₀ m₀ h J b : ℕ} {f g : ℕ → ℕ} {χ : Option ℕ}

open Exposure.Flow.Single
open MovingPairs (Options)

open Exponent Exponent.Nearest Exponent.Count Exponent.LiftedSlice

/-- At the chosen input height h, use the new estimate. The old test
extends the price function to all other sizes. -/
def specialize (V : Short.Motion χ) (h n : ℕ) (p : ℕ → ℕ)
    (test : ∀ (q : ℕ) {S : Sample R3 χ} {F : S.label → S.label → Prop}
      {b : ℕ} {a z : Fin b → ℝ}, Budget.levels S.n = h → n ≤ b → (∀ t, 0 ≤ a t) →
      (∀ t, a t ≤ z t) → (∀ ⦃t u⦄, t < u → 100*z t < a u) →
      (∀ ⦃x y⦄, F x y → Moves S a z x y) → Sparse univ F q (p b)) :
    Short.Motion χ where
  need := n + V.need
  price b t := if t = h then p b else V.price b t
  slow b := by
    refine ((Short.Slow.const (p b)).add (V.slow b)).mono ?_
    intro t
    split <;> omega
  cover := by
    intro q S F b a z many
    split
    next t => exact test q t (by omega)
    exact V.cover q (by omega)

structure Profile (V : ℕ → Short.Motion χ) : Prop where
  need : Rate .height 0 (fun h => (V h).need)
  price : ∀ b : ℕ → ℕ, Rate .height 1 (fun h => (V h).price (b h) h)

end
end Voronoi.MotionBound
