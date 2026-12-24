import Voronoi.ShortPairs.Radius
import Voronoi.Visits.Change

/-!
# Lengths and slopes at an observation of a short pair
-/

namespace Voronoi.ShortPairs

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {a t h w g : Finset S.label → ℝ}
open Breadth Paths

def length (S : Sample R3 χ) (i : Finset S.label) (x y : S.label) :=
  ‖S.Q i y-S.Q i x‖

def rate (S : Sample R3 χ) (i : Finset S.label) (x y : S.label) :=
  length S i x y / S.r i

def slope (S : Sample R3 χ) (i : Finset S.label) (x z : S.label) :=
  |inner ℝ (S.L z).u (normal S i x)|

def angle (S : Sample R3 χ) (i j : Finset S.label) (x : S.label) :=
  ‖normal S i x-normal S j x‖

theorem length_pos (e : S.Hit i x y) : 0 < length S i x y :=
  norm_sub_pos_iff.mpr (different e.symm)

theorem rate_pos (e : S.Hit i x y) : 0 < rate S i x y :=
  div_pos (length_pos e) (S.positive_r _ e.mem)

theorem rate_mul (e : S.Hit i x y) : S.r i * rate S i x y = length S i x y :=
  mul_div_cancel₀ _ (S.positive_r _ e.mem).ne'

theorem side_le (S : Sample R3 χ) (i : Finset S.label) (x y : S.label) :
    ‖side S i x y‖ ≤ length S i x y :=
  Returns.closest _ _ _

theorem length_comm (S : Sample R3 χ) (i : Finset S.label) (x y : S.label) :
    length S i x y = length S i y x := norm_sub_rev _ _

theorem gap_slope (S : Sample R3 χ) (i j : Finset S.label) (x y : S.label) :
    slope S i x y ≤ slope S j x y + ‖(S.L x).u-(S.L y).u‖ * angle S i j x := by
  have t := abs_real_inner_le_norm ((S.L y).u-(S.L x).u) (normal S i x-normal S j x)
  rw [inner_sub_left,inner_sub_right,inner_sub_right,normal_orth,normal_orth,
    sub_self,sub_zero,norm_sub_rev (S.L y).u] at t
  exact (sub_le_iff_le_add'.mp ((le_abs_self _).trans ((abs_abs_sub_abs_le _ _).trans t)))

theorem slope_size (mi : i ∈ S.M) (x : S.label) (z : S.label) :
    S.r i*slope S i x z ≤ length S i x z ∧
    length S i x z ≤ S.r i*slope S i x z + ‖side S i z x‖ := by
  let L := S.L z
  have a : S.r i*slope S i x z = ‖S.Q i z-L.foot (S.Q i x)‖ := by
    change S.r i*|inner ℝ L.u (normal S i x)| = ‖L.foot (S.X i)-L.foot (S.Q i x)‖
    rw [Site.foot,Site.foot,Site.atStation,Site.atStation,add_sub_add_left_eq_sub,
      ← sub_smul,norm_smul,L.unit,mul_one,Site.station,Site.station,← inner_sub_right,
      ← ContactOrder.residual mi x,real_inner_smul_right,Real.norm_eq_abs,abs_mul,
      abs_of_pos (S.positive_r _ mi)]
  rw [a]
  constructor
  · have e := Aspect.station L (S.Q i z) (S.Q i x)
    have f : L.foot (S.Q i z) = S.Q i z := by
      change L.foot (L.atStation (L.station (S.X i))) = _
      rw [Site.foot,L.station_at]
      rfl
    rwa [f] at e
  have f := norm_sub_le_norm_sub_add_norm_sub (S.Q i z) (L.foot (S.Q i x)) (S.Q i x)
  rw [norm_sub_rev (L.foot (S.Q i x)) (S.Q i x)] at f
  exact f

end
end Voronoi.ShortPairs
