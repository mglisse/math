import Voronoi.Flank.Line

/-!
# Finding the useful side using only the pivot data
-/

namespace Voronoi.Flank

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

open Watch Steering
variable {u v w : Site R3} {X A : Sphere u} {Y : Sphere v} {P Q N T : R3}
variable {r b B G D d h t R L K σ ξ α ε δ γ η ρ : ℝ} {f : Frame R3}

def Favors (X : Sphere u) (v : Site R3) (d α : ℝ) :=
  100*α*(gap u v*X.r) ≤ d

theorem View.sound (s : View X v d h α) (x : Cap f X) (a : Cap f A)
    (l : Favors X v d α → turn X A ≤ 2*α)
    (r : ¬ Favors X v d α → 10^8*α ≤ turn X A) :
    Sound X.r d α (turn X A) |read A.n v| := by
  have p := mul_nonneg (show 0 ≤ gap u v from norm_nonneg _) X.pos.le
  by_cases t : Favors X v d α
  · have g := delta X A v
    apply Flank.before s.dia s.pos s.long _ p t (l t)
    linarith only [mul_le_mul_of_nonneg_left ((abs_le.mp
      ((abs_abs_sub_abs_le ..).trans g)).1) X.pos.le]
  apply Flank.after s.dia s.pos ((X.read_le v).trans s.short)
    _ p (lt_of_not_ge t) (r t)
  linarith only [mul_le_mul_of_nonneg_right (Gauge.direction x a s.parallel) X.pos.le]

end
end Voronoi.Flank
