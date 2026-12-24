import Voronoi.Midpoints.Stability

/-!
# An affine track for both contacts of a thin chord
-/

namespace Voronoi.Midpoints

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {a t : Finset S.label → ℝ}
open Breadth Paths
open Precision
variable {b₀' : Finset S.label → ℕ} {r₀ s₀ : ℕ} {T₀ U₀ : Finset S.label}
open ShortPairs
variable {b : Finset S.label → ℕ}
variable {f : Frame R3} {s₁ : Bool}

namespace View
variable (p : View S a i x y D B) (q : View S a j x y D B)
include p q

/-- The smaller transverse width can be measured at either observation. -/
theorem widths (move : 10*‖S.Q j x-S.Q i x‖ ≤ D)
    (w : Powers.width S i x y ≤ H ∨ Powers.width S j x y ≤ H) :
    Powers.width S i x y ≤ 13*B*H ∧ Powers.width S j x y ≤ 13*B*H := by
  have b := p.one
  have t := p.pos
  have l : ‖S.Q j x-S.Q i x‖ ≤ D := by linarith only [move,t]
  have z : 1 ≤ 13*B := by linarith only [b]
  rcases w with w|w
  · have u : 0 ≤ H := ((norm_nonneg _).trans (le_max_left ..)).trans w
    exact ⟨w.trans (le_mul_of_one_le_left u z),
      (p.width_le q l).trans (mul_le_mul_of_nonneg_left w (zero_le_one.trans z))⟩
  have u : 0 ≤ H := ((norm_nonneg _).trans (le_max_left ..)).trans w
  rw [norm_sub_rev] at l
  exact ⟨(q.width_le p l).trans (mul_le_mul_of_nonneg_left w (zero_le_one.trans z)),
    w.trans (le_mul_of_one_le_left u z)⟩

/-- Two estimates with a common error, independent of both radii. -/
theorem track (g : Stations.Caps S f) (si : Sign S a f i x s₁) (sj : Sign S a f j x s₁)
    (move : 10*‖S.Q j x-S.Q i x‖ ≤ D) (r : S.r j ≤ S.r i)
    (w : Powers.width S i x y ≤ H ∨ Powers.width S j x y ≤ H) :
    ‖motion S i j x y‖ + ‖deviation S i j x y‖ ≤ 10^11*B^3*H := by
  have u := p.turn_le q g si sj move r
  obtain ⟨wi,wj⟩ := p.widths q move w
  have v := p.midpoint q move r u wi wj
  have z := p.vector q r u wi wj
  linarith only [v,z,norm_nonneg (motion S i j x y)]

/-- Each endpoint travels the corresponding fraction of its half chord
towards the old midpoint, up to a common error. -/
theorem contacts (g : Stations.Caps S f) (si : Sign S a f i x s₁) (sj : Sign S a f j x s₁)
    (move : 10*‖S.Q j x-S.Q i x‖ ≤ D) (r : S.r j ≤ S.r i)
    (w : Powers.width S i x y ≤ H ∨ Powers.width S j x y ≤ H) :
    ‖(2:ℝ) • (S.Q j x-S.Q i x) - (1-S.r j/S.r i) • (S.Q i y-S.Q i x)‖ ≤
      10^11*B^3*H ∧
    ‖(2:ℝ) • (S.Q j y-S.Q i y) - (1-S.r j/S.r i) • (S.Q i x-S.Q i y)‖ ≤
      10^11*B^3*H := by
  have v := p.track q g si sj move r w
  constructor
  · convert (norm_add_le ..).trans v using 2
    rw [deviation,ratio_vector p.hit,motion]
    module
  convert (norm_sub_le ..).trans v using 2
  rw [deviation,ratio_vector p.hit,motion]
  module

end View

end
end Voronoi.Midpoints
