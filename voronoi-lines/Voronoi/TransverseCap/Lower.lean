import Voronoi.TransverseCap.Normal
import Voronoi.Travel.Advance

/-!
# The opposite inequality from a nearby larger configuration
-/

namespace Voronoi.TransverseCap

open Finset Exponent Exponent.Count Exponent.Nearest ContactOrder Transverse Nearby Breadth
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v : S.label}
variable {N O P Q U V X Y Z : R3} {a b c d t r s ε η δ θ J H A B C D E K M R : ℝ}
variable {n m q : ℕ} {F : Finset (Finset S.label)} {w : Finset S.label → ℝ}

/-- The extra distant contact can come from an observation with
comparable radius. No direction gap is used in this lower estimate. -/
theorem lower (m : i ∈ S.M) (mx : x ∈ i) (n : j ∈ S.M) (my : y ∈ j)
    (a : Loan S η D i k) (p : 0 < η) (tiny : 10^18*η ≤ 1)
    (near : 10^15*‖S.Q j y-S.Q i x‖ ≤ D) (gap : 10^8*S.r i ≤ S.r j) :
    D ≤ 4000*S.r i*‖normal S i x-normal S j y‖ := by
  have cfg : Setup (1/1000) (1/10^15) η (10^8) := by
    refine ⟨by norm_num,by norm_num,by norm_num,by norm_num,p,?_,by norm_num⟩
    linarith only [tiny]
  obtain ⟨z,h,b,d⟩ := a.close x mx
  obtain ⟨v,u⟩ := Travel.arm a.mem z
  have pd : 0 < D := a.size ▸ S.positive_d k a.mem
  have l : 100*(1/1000 : ℝ)*D ≤ ‖S.Q k v-S.Q k z‖ := by
    linarith only [u.big,a.size,pd]
  have pos : 0 < ‖S.Q k v-S.Q k z‖ := by linarith only [l,pd]
  have t : ‖S.Q k v-S.Q k z‖ ≤ D := by
    rw [← a.size,← dist_eq_norm]
    exact (S.s.mark _ a.mem).spread _ u.mem _ h
  have f := pressure cfg pd (S.positive_r _ m) (S.positive_r _ a.mem)
    (within_band a.mem m a.band) (S.positive_r _ n)
    (show ‖S.Q j y-S.Q k z‖ ≤ 3*(1/10^15 : ℝ)*D by
      linarith only [b,near,mul_le_mul_of_nonneg_right tiny pd.le,
        norm_sub_le_norm_sub_add_norm_sub (S.Q j y) (S.Q i x) (S.Q k z),pd])
    d l t (Frame.dir_eq pos) (chord a.mem h u.mem) (support a.mem h j y) (support n my k v)
  have z := (f.rise cfg (Frame.dir_unit pos) pd (S.positive_r _ m) (S.positive_r _ n) gap).1
  linarith only [z]

end
end Voronoi.TransverseCap
