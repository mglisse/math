import Voronoi.Exponent.PrepareHeight

/-!
# Power and vertical components near a reference foot

At the reference center the best score is zero. This single mark
bounds the positive altitude of each offset quadratically in its own
size, even when it is arbitrarily close to the origin.
-/

namespace Voronoi.Exponent.NearFoot

open Set Finset Count Height Nearest
open scoped Classical

variable {χ : Option ℕ}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {S : Sample E χ} {N M X Y : E} {i j : Finset S.label} {x y : S.label}
variable {α β K H C t d r δ η ε θ γ μ : ℝ} {q n b : ℕ}

theorem horizontal_dot (unit : ‖N‖ = 1) (X Y : E) :
    |inner ℝ (h N X) (h N Y)| ≤ ‖h N X‖*‖Y‖ :=
  (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (h_bound unit _) (norm_nonneg _))

variable {o : Finset S.label}

namespace Prepared

variable (a : Prepared S N α θ o)
include a

theorem alt_pos (hi : i ∈ S.M) : 0 < S.Z N i :=
  (by norm_num : (0:ℝ) < 1/2).trans_le (a.height _ hi).1

theorem power (i : Finset S.label) (x : S.label) :
    inner ℝ (S.W N i) (h N (S.Q i x)) + S.Z N i*z N (S.Q i x) - ‖S.Q i x‖^2/2 =
      (S.L x).score (S.X i) := by
  rw [← (S.L x).power,dot a.unit (S.X i)]
  rfl

theorem nonneg (hi : i ∈ S.M) (hx : x ∈ i) : 0 ≤ (S.L x).score (S.X i) := by
  obtain ⟨y,_,z⟩ := a.zero
  have h := (S.L y).power_at (S.X i) ((S.L y).station (S.X o))
  rw [← Site.foot,← Sample.Q,z,inner_zero_right,norm_zero,zero_pow (by decide)] at h
  linarith only [h,(S.s.mark _ hi).wins.win hx y,
    sq_nonneg ((S.L y).station (S.X o)-(S.L y).station (S.X i))]

theorem reference (x : S.label) (t : ℝ) :
    S.Z N o*z N ((S.L x).atStation t) ≤
      ‖(S.L x).atStation t‖^2/2 + ‖S.W N o‖*‖(S.L x).atStation t‖ := by
  obtain ⟨y,hy,q⟩ := a.zero
  have zero := a.power o y
  simp only [q,map_zero,inner_zero_right,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0)] at zero
  have c := (S.L x).power_at (S.X o) t
  rw [dot a.unit] at c
  have h : |inner ℝ (S.W N o) (h N ((S.L x).atStation t))| ≤
      ‖S.W N o‖*‖(S.L x).atStation t‖ := horizontal_dot a.unit _ _
  rw [Sample.W,Sample.Z] at *
  linarith only [zero,c,(S.s.mark _ a.mem).wins.win hy x,(abs_le.mp h).1,
    sq_nonneg (t-(S.L x).station (S.X o))]

theorem offset (x : S.label) : z N (S.L x).p ≤ 3*‖(S.L x).p‖^2 := by
  rcases (norm_nonneg (S.L x).p).eq_or_lt with e|p
  · rw [norm_eq_zero.mp e.symm,map_zero,norm_zero]; norm_num
  have h := a.reference x 0
  rw [Site.atStation,zero_smul,add_zero] at h
  apply (mul_le_mul_iff_right₀ (a.alt_pos a.mem)).mp
  linarith only [h,mul_le_mul_of_nonneg_right (a.ref x p) p.le,
    mul_le_mul_of_nonneg_right (a.height _ a.mem).1 (sq_nonneg ‖(S.L x).p‖)]

theorem short (hi : i ∈ S.M) : α*S.d i ≤ S.d i/100 := by
  linarith only [mul_le_mul_of_nonneg_right a.small (S.positive_d i hi).le]

theorem foot (hi : i ∈ S.M) (hx : x ∈ i) : ‖S.Q i x‖ ≤ 2*S.d i := by
  obtain ⟨y,hy,b⟩ := a.near i hi
  have h : dist (S.Q i x) (S.Q i y) ≤ S.d i := (S.s.mark _ hi).spread x hx y hy
  rw [dist_eq_norm] at h
  linarith only [norm_sub_norm_le (S.Q i x) (S.Q i y),h,b,a.short hi,S.positive_d i hi]

theorem near_alt (hi : i ∈ S.M) (hx : x ∈ i) (small : ‖S.Q i x‖ ≤ α*S.d i) :
    |z N (S.Q i x)| ≤ 3*(α*S.d i)^2 := by
  have p := (norm_nonneg _).trans small
  have g : S.Z N o*z N (S.Q i x) ≤ ‖S.Q i x‖^2/2 + ‖S.W N o‖*‖S.Q i x‖ :=
    a.reference x ((S.L x).station (S.X i))
  have hs : ‖S.W N o‖ ≤ α*S.d i :=
    (a.hor _ a.mem).trans (mul_le_mul_of_nonneg_left (a.least _ hi) a.pos.le)
  have f : |inner ℝ (S.W N i) (h N (S.Q i x))| ≤ (α*S.d i)*(α*S.d i) :=
    (horizontal_dot a.unit _ _).trans (mul_le_mul (a.hor i hi) small (norm_nonneg _) p)
  apply abs_le.mpr
  constructor
  · apply (mul_le_mul_iff_right₀ (a.alt_pos hi)).mp
    linarith only [(abs_le.mp f).2,a.nonneg hi hx,a.power i x,sq_nonneg ‖S.Q i x‖,
      mul_le_mul_of_nonneg_right (a.height _ hi).1 (sq_nonneg (α*S.d i)),sq_nonneg (α*S.d i)]
  · apply (mul_le_mul_iff_right₀ (a.alt_pos a.mem)).mp
    linarith only [g,mul_le_mul hs small (norm_nonneg _) p,pow_le_pow_left₀ (norm_nonneg _) small 2,
      mul_le_mul_of_nonneg_right (a.height _ a.mem).1 (sq_nonneg (α*S.d i))]

end Prepared
end Voronoi.Exponent.NearFoot
