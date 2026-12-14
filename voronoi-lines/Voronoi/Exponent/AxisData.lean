import Voronoi.Exponent.Flags

/-!
# The order comparisons on actual marks

The projections and the extra distant foot in (39) all come
from the same full input. There is no assumption of a strict
pair win against the other two roles in this comparison.
-/

namespace Voronoi.Exponent.Nearest

open Finset Height Polar

variable {χ : Option ℕ}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {S : Sample E χ} {C H δ : ℝ} {N : E}
variable {i j : Finset S.label} {x y : S.label}

namespace Sample

noncomputable def Z (S : Sample E χ) (N : E) (i : Finset S.label) := z N (S.X i)
noncomputable def W (S : Sample E χ) (N : E) (i : Finset S.label) := h N (S.X i)
noncomputable def V (S : Sample E χ) (N : E) (i : Finset S.label) :=
  (S.Z N i)⁻¹ • S.W N i
noncomputable def T (S : Sample E χ) (N : E) (i : Finset S.label) :=
  Frame.direction (S.W N i)

theorem beta (S : Sample E χ) (N : E) (i : Finset S.label) :
    β S N i = ‖S.W N i‖ / S.Z N i := rfl

theorem viewing (p : 0 < S.Z N i) : (S.Z N i)⁻¹ • S.X i = N+S.V N i := by
  rw [V,W,horizontal,smul_sub]
  change _ = N + ((S.Z N i)⁻¹ • S.X i - (S.Z N i)⁻¹ • S.Z N i • N)
  rw [inv_smul_smul₀ p.ne',add_sub_cancel]

theorem view_size (p : 0 < S.Z N i) : ‖S.V N i‖ = β S N i := by
  rw [V,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr p),beta,div_eq_inv_mul]

theorem split_view (S : Sample E χ) (N : E) (i : Finset S.label) :
    S.V N i = β S N i • S.T N i := by
  by_cases zero : ‖S.W N i‖ = 0
  · simp [beta,V,norm_eq_zero.mp zero]
  rw [T,Frame.direction,beta,smul_smul,V,div_eq_inv_mul,mul_assoc,mul_inv_cancel₀ zero,mul_one]

theorem tie_norm (g : S.Hit j x y) (N : E) :
    ‖S.Q j y‖^2 = ‖S.Q j x‖^2 + 2 * inner ℝ (S.W N j) ((S.L x).p-(S.L y).p) +
      2*S.Z N j*(z N (S.L x).p-z N (S.L y).p) +
        2*(‖(S.L y).p‖^2-‖(S.L x).p‖^2) := by
  refine Pressure.foot_difference (S.W N j) (S.L x).p (S.L y).p
    ((S.L x).station_norm _) ((S.L y).station_norm _) ?_
  have project (k : S.label) :
      inner ℝ (S.W N j) (S.L k).p+S.Z N j*z N (S.L k).p =
        inner ℝ (S.L k).p (S.X j) := by
    rw [W,Z,alt N (S.L k).p,real_inner_comm (S.X j) (S.L k).p,
      ← real_inner_smul_left,← inner_add_left,Height.split]
  rw [project,project]
  exact g.tie

end Sample

namespace Axis

variable (a : Axis S N C)
include a

theorem alt (hi : i ∈ S.M) : 0 < S.Z N i := by
  obtain ⟨x,hx,_⟩ := Sample.far hi
  exact (a.data i hi x hx).alt

theorem horizontal (hi : i ∈ S.M) : ‖S.W N i‖ ≤ C*S.d i := by
  obtain ⟨x,hx,_⟩ := Sample.far hi
  exact (a.data i hi x hx).hor

theorem error (hi : i ∈ S.M) : |S.Z N i-S.r i| ≤ C*S.d i := by
  obtain ⟨x,hx,_⟩ := Sample.far hi
  have b : |S.Z N i/S.r i-1| ≤ C*S.d i/S.r i := (a.data i hi x hx).height
  have p := S.positive_r i hi
  rw [← div_self p.ne',← sub_div,abs_div,abs_of_pos p] at b
  exact (div_le_div_iff_of_pos_right p).mp b

theorem comparable (sm : SmallDiameter H S) (large : 2*C ≤ H)
    (hi : i ∈ S.M) : S.r i/2 ≤ S.Z N i ∧ S.Z N i ≤ 2*S.r i := by
  obtain ⟨x,y⟩ := abs_le.mp (a.error hi)
  have d := mul_le_mul_of_nonneg_right large (S.positive_d i hi).le
  constructor <;> linarith only [x,y,d,sm.2 i hi,S.positive_r i hi]

theorem small (sm : SmallDiameter H S) (large : 2*C ≤ H)
    (hi : i ∈ S.M) : H*S.d i ≤ 2*S.Z N i :=
  (sm.2 i hi).le.trans (by linarith only [(a.comparable sm large hi).1])

theorem cap (sm : SmallDiameter H S) (large : 2*C ≤ H)
    (pd : 0 < δ) (cut : 2*C ≤ δ*H) (hi : i ∈ S.M) : β S N i ≤ δ := by
  rw [Sample.beta,div_le_iff₀ (a.alt hi)]
  linarith only [mul_le_mul_of_nonneg_right cut (S.positive_d i hi).le,
    mul_le_mul_of_nonneg_left (a.small sm large hi) pd.le,a.horizontal hi]

theorem pressure (hi : i ∈ S.M) (hx : x ∈ i) (hj : j ∈ S.M) (hy : y ∈ j) :
    ((S.Z N i)⁻¹-(S.Z N j)⁻¹)*(‖S.Q i x‖^2-‖S.Q j y‖^2)/2 ≤
      inner ℝ (S.V N i-S.V N j) (S.Q i x-S.Q j y) :=
  Pressure.height _ _ _ _ N _ _ (a.alt hi) (a.alt hj)
    (Sample.viewing (a.alt hi)) (Sample.viewing (a.alt hj))
    (Sample.ball hi hx _ _) (Sample.ball hj hy _ _)

theorem offset_gap (g : S.Hit i x y) :
    |z N (S.L x).p-z N (S.L y).p| ≤ 3*C^2*S.d i^2/S.Z N i :=
  (a.data i g.mem _ g.left).vertical (a.data i g.mem _ g.right) a.unit g.tie

end Axis
end Voronoi.Exponent.Nearest
