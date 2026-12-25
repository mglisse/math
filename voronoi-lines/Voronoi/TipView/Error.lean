import Voronoi.TipView.Direction

/-!
# Error budget relative to the contact diameter
-/

namespace Voronoi.TipView

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies PlaneCopies Compression ContactOrder RaySteps PinnedRows
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c M H R : ℝ} {i j l l' : Fin n} {t : Fin b ↪o Fin n}
variable {T : Table S Z n} {Y : Z → R3} {U N O P Q : R3} {σ : Bool → Bool}
variable {B η ε C μ δ ξ : ℝ} {I I' : Finset S.label} {r r' : S.label}
variable {X X₀ N₀ : R3}

def loss (K : ℝ) := 5+8*K+2*K^2

theorem square (pg : 0 < G) (pr : 0 < R) (pk : 0 < K) (pt : 0 ≤ A)
    (tall : G*D ≤ R) (size : A*R ≤ 2*K*D) :
    G*R*(A^2/2) ≤ 2*K^2*D := by
  have t : G*A ≤ 2*K := by
    refine le_of_mul_le_mul_right ?_ pr
    linarith only [mul_le_mul_of_nonneg_left size pg.le,mul_le_mul_of_nonneg_left tall pk.le]
  linarith only [mul_le_mul t size (mul_nonneg pt pr.le) (by positivity)]

theorem tracks (u : ‖N‖ = 1) (v : ‖U‖ = 1) (pr : 0 < R) (pk : 0 < K) (pg : 0 < G)
    (pu : 0 < ‖U-N₀‖) (px : 0 < ξ) (small : ξ ≤ 1/4)
    (center : X = P + R • U) (tall : G*D ≤ R) (wide : D ≤ K*‖U-N₀‖*R)
    (chord : G*‖P‖ ≤ 5*D) (pole : G*‖N₀-N‖*R ≤ 8*K*D)
    (ang : ‖U-N‖*R ≤ 2*K*D) (high : 16*loss K*K ≤ ξ*G) :
    Tracks (Height.h N X) (U-N₀) R ξ := by
  have q := square pg pr pk (norm_nonneg _) tall ang
  have err : G*‖Height.h N X-R • (U-N₀)‖ ≤ loss K*D := by
    unfold loss
    linarith only [q,mul_le_mul_of_nonneg_left (horizontal_error (N₀:=N₀) u v pr center)
      pg.le,pole,chord]
  refine ⟨pr,pu,small,px,le_of_mul_le_mul_left ?_ pg⟩
  have f : 0 ≤ loss K := by unfold loss; positivity
  linarith only [err,mul_le_mul_of_nonneg_left wide f,
    mul_le_mul_of_nonneg_right high (mul_pos pr pu).le]

end
end Voronoi.TipView
