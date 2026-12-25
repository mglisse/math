import Voronoi.StationStars.Drop

/-!
# Longitudinal estimates independent of the local origin
-/

namespace Voronoi.StationStars

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies PlaneCopies Compression ContactOrder RaySteps Stations Log.Cut.Overlap
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c M H R : ℝ} {i j l l' : Fin n} {t : Fin b ↪o Fin n}
variable {T : Table S Z n} {Y : Z → R3} {U N O P Q : R3} {σ : Bool → Bool}
variable {B η ε C μ δ ξ : ℝ} {I I' : Finset S.label} {r r' : S.label}
variable {f : Frame R3} {s : ℝ} {w : Finset S.label → ℝ}
variable {T₈ : Table S Z 8} {R₀ : Fin 8 → Set ℝ}

variable {x₀ y₀ z₀ : S.label} {I₂ I₃ : Finset S.label}

theorem long_first (p : S.Hit I x₀ y₀) (h : 1000000000*S.d I ≤ D)
    (t : Move S f D I x₀ I' x₀) :
    500000*|inner ℝ (S.L y₀).u (normal S I x₀)| ≤
      Stations.value S f I x₀-Stations.value S f I' x₀ := by
  have a := Local.axis_bound (S.L y₀).unit (normal S I x₀-normal S I y₀)
  rw [real_inner_comm (S.L y₀).u,inner_sub_right,normal_orth,sub_zero] at a
  have r := S.positive_r _ p.mem
  have b := mul_le_mul_of_nonneg_left a r.le
  rw [Breadth.same_station p.mem] at b
  apply le_of_mul_le_mul_left _ r
  linarith only [b,Aspect.span p.mem p.left p.right,t.margin,h,S.positive_d _ p.mem]

theorem long_last (g : Caps S f) (p : S.Hit I x₀ y₀) (h : 1000000000*S.d I ≤ D)
    (t : Move S f D I x₀ I' x₀) :
    250000*|inner ℝ (S.L y₀).u (normal S I' x₀)| ≤
      Stations.value S f I x₀-Stations.value S f I' x₀ := by
  let a := inner ℝ (S.L y₀).u (normal S I x₀)
  let b := inner ℝ (S.L y₀).u (normal S I' x₀)
  let X := normal S I x₀ - normal S I' x₀
  have u := (abs_real_inner_le_norm ((S.L y₀).u-(S.L x₀).u) X).trans
    (mul_le_mul_of_nonneg_right (g.apart p.mem p.right p.left) (norm_nonneg _))
  unfold X at u
  rw [inner_sub_left,inner_sub_right,inner_sub_right,normal_orth,normal_orth,
    sub_zero,sub_zero] at u
  have s := abs_sub a (a-b)
  rw [sub_sub_cancel] at s
  unfold a b at s
  linarith only [s,u,long_first p h t,t.turn,norm_nonneg (normal S I x₀-normal S I' x₀)]

end
end Voronoi.StationStars
