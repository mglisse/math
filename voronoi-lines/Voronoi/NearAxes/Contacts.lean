import Voronoi.NearAxes.Sight

/-!
# Transporting the core data along two incident edges
-/

namespace Voronoi.NearAxes

open Finset Exponent Exponent.Count Exponent.Nearest Angular Height ContactOrder ShiftAngles
open scoped Classical
noncomputable section

variable {d n q m b : ℕ} {S : Sample R3 (some d)}
variable {i j k : Finset S.label} {x y u v : S.label}
variable {c t r A C : ℝ} {X V B O : R3} {f : Frame R3} {o : Bool}
variable {p : Polar.Parameters R3 q} {w : S.label → Bool}

theorem contact_gap (a : S.Hit i x y) :
    S.r i*‖normal S i x - normal S i y‖ = chord S i x y := by
  have e : S.r i • (normal S i x-normal S i y) = S.Q i y-S.Q i x := by
    rw [smul_sub,residual a.mem,residual a.mem]
    abel
  have t := congrArg norm e
  rw [norm_smul,Real.norm_of_nonneg (S.positive_r i a.mem).le,norm_sub_rev (S.Q _ _)] at t
  rwa [ShiftAngles.chord,dist_eq_norm]

theorem across (band : ContactOrder.band S) (a : S.Hit i x y) :
    dist (point S x i) (point S y i) ≤ chord S i x y := by
  rw [Prod.dist_eq]
  refine max_le le_rfl ?_
  change dist (normal S i x) (normal S i y) ≤ _
  rw [dist_eq_norm]
  exact (le_mul_of_one_le_left (norm_nonneg _) (band _ a.mem).1).trans_eq (contact_gap a)

theorem side (band : ContactOrder.band S) (a : S.Hit i x y) (m : u = x ∨ u = y) :
    dist (point S x i) (point S u i) ≤ chord S i x y := by
  rcases m with rfl|rfl
  · rw [dist_self]; exact dist_nonneg
  exact across band a

theorem bridge {l : S.label} (band : ContactOrder.band S)
    (a : S.Hit i x y) (b : S.Hit k u v)
    (m : l = x ∨ l = y) (n : l = u ∨ l = v)
    (adj : dist (point S l i) (point S l k) ≤ 2*c*t)
    (d₀ : chord S i x y ≤ c*t) (d₁ : chord S k u v ≤ c*t) :
    dist (point S x i) (point S u k) ≤ 4*c*t := by
  have h := dist_triangle (point S x i) (point S l i) (point S u k)
  have f := dist_triangle_right (point S l i) (point S u k) (point S l k)
  linarith only [h,f,side band a m,side band b n,adj,d₀,d₁]

theorem moved_dist (a : S.Hit i x y) :
    dist (point S x i) (origin S i x y, normal S i x) = chord S i x y := by
  rw [Prod.dist_eq]
  change max (dist (S.Q i x) (origin S i x y)) (dist (normal S i x) (normal S i x)) = _
  rw [dist_comm,shift_dist a,dist_self,max_eq_left (chord_pos a).le]

end
end Voronoi.NearAxes
