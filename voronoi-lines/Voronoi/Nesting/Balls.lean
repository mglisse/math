import Mathlib.Analysis.Normed.Affine.AddTorsor
import Voronoi.Nesting.Angle

/-!
# Nesting of the balls with the tested chords as diameters
-/

namespace Voronoi.Nesting

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {S : Sample R3} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n l₀ n₀ k₀ b₀ m : ℕ} {P : Angles} {F G : S.label → S.label → Prop}
variable {a t : Finset S.label → ℝ}
open Breadth Paths
open Precision
variable {b₀' : Finset S.label → ℕ} {r₀ s₀ : ℕ} {T₀ U₀ : Finset S.label}
open ShortPairs
variable {b : Finset S.label → ℕ}
variable {f : Frame R3} {s₁ : Bool}
open Midpoints
variable {o : Bool}
open Rungs
variable {b₁ s₀ w ρ₀ : ℝ}

/-- The factor nine leaves space for later perturbations of the center. -/
theorem inside (p : Pair S a i j x y v D B) (q : Pair S a j i x v y D B)
    (t : Predict S i x y o) (u : Predict S j x v o)
    (r : 100*S.r i ≤ S.r j)
    (w : 100*loss S i x y B ≤ length S i x y)
    (z : 100*loss S j x v B ≤ length S j x v) :
    9*length S i x y + dist (midpoint ℝ (S.Q i x) (S.Q i y))
        (midpoint ℝ (S.Q j x) (S.Q j v)) < length S j x v/2 := by
  obtain ⟨l,g⟩ := travel p q t u r w z
  have a := length_pos p.start.hit
  have n : 0 ≤ Travel.orient o (Travel.step S i j x) := by linarith only [l,a]
  have e : ‖S.Q j x-S.Q i x‖ = Travel.orient o (Travel.step S i j x) :=
    (Travel.length ..).trans (signed_abs n)
  have f := center (dot q u n) (by rwa [e])
  rw [e,← ShortPairs.length] at f
  have h := dist_triangle (midpoint ℝ (S.Q i x) (S.Q i y))
    (S.Q i x) (midpoint ℝ (S.Q j x) (S.Q j v))
  rw [dist_midpoint_left,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 2),
    dist_comm (S.Q i x) (S.Q i y),dist_eq_norm (S.Q i y),← ShortPairs.length] at h
  linarith only [f,h,l,a]

/-- At the shared line the two partners are allowed to be different.
Each chord defines an ordinary Euclidean ball with that diameter. -/
theorem nested (p : Pair S a i j x y v D B) (q : Pair S a j i x v y D B)
    (t : Predict S i x y o) (u : Predict S j x v o)
    (r : 100*S.r i ≤ S.r j)
    (w : 100*loss S i x y B ≤ length S i x y)
    (z : 100*loss S j x v B ≤ length S j x v) :
    Metric.closedBall (midpoint ℝ (S.Q i x) (S.Q i y)) (9*length S i x y) ⊆
      Metric.ball (midpoint ℝ (S.Q j x) (S.Q j v)) (length S j x v/2) :=
  Metric.closedBall_subset_ball' (inside p q t u r w z)

end
end Voronoi.Nesting
