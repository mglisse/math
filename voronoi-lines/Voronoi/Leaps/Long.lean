import Voronoi.Leaps.Paths

/-!
# The relative width cannot grow very fast on a returning long pair
-/

namespace Voronoi.Leaps

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {a t : Finset S.label → ℝ}
open Breadth Paths
open ContactOrder hiding value
open ShortPairs Midpoints
variable {e e' : Bool} {B₁ B₂ : Site R3} {D₀ : R3} {α β γ : ℝ}
variable {f : Frame R3} {s₁ : Bool} {w : Finset S.label → ℝ}
variable {b : Finset S.label → ℝ}
open TwoScales Precision
variable {W₀ : Chords.Table S n₀} {B₀ : Stations.Data S.label} {π : ℕ → ℕ}

/-- The factor b is the m-th root of diameter over transverse width. -/
structure Long (S : Sample R3 χ) (a b : Finset S.label → ℝ) (m : ℕ) (i : Finset S.label)
    (x y : S.label) : Prop where
  hit : S.Hit i x y
  thick : a i*S.d i ≤ 18*Powers.width S i x y
  span : S.d i ≤ 2*length S i x y
  root : a i*(b i)^m = 1
  large : 1 ≤ b i

theorem limit (p : Measurements S a t) (u : Long S a b m i x y) (v : Long S a b m j x y)
    (d : S.d i ≤ S.d j)
    (near : ∀ z, z = x ∨ z = y → dist (S.Q i z) (S.Q j z) ≤ 4*S.d j) :
    a j ≤ 450*a i := by
  have B := (p.band _ u.hit.mem).2
  have c : Powers.width S i x y ≤ a i*S.d i :=
    max_le (B x u.hit.left y u.hit.right) (B y u.hit.right x u.hit.left)
  have f : Powers.width S j x y ≤ Bundle.gap (S.L x).u (S.L y).u * (4*S.d j) +
      Powers.width S i x y :=
    Visits.change _ _ _ _ (by rw [dist_comm]; exact near _ (.inl rfl))
      (by rw [dist_comm]; exact near _ (.inr rfl))
  have g := Precision.both p u.hit.mem u.hit.left u.hit.right
  apply le_of_mul_le_mul_right _ (S.positive_d _ v.hit.mem)
  linarith only [v.thick,f,c,mul_le_mul_of_nonneg_left d (p.pa _ u.hit.mem).le,
    mul_le_mul_of_nonneg_right g (S.positive_d _ v.hit.mem).le]

theorem root_le (p : Measurements S a t) (u : Long S a b m i x y) (v : Long S a b m j x y)
    (a₀ : a j ≤ 450*a i) (h : 1 ≤ m) : b i ≤ 450*b j := by
  have w : 0 < b j := one_pos.trans_le v.large
  apply le_of_pow_le_pow_left₀ (show m ≠ 0 by omega) (by positivity)
  rw [mul_pow]
  have z : (450:ℝ) ≤ 450^m := by
    simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 450) h
  apply le_of_mul_le_mul_left _ (p.pa _ u.hit.mem)
  rw [u.root,←v.root,← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (a₀.trans ((mul_comm _ _).le.trans (mul_le_mul_of_nonneg_left z (p.pa _ u.hit.mem).le)))
    (by positivity)

theorem pressure_eq (p : Measurements S a t) (u : Long S a b m i x y) :
    t i = (b i)^m*S.d i := by
  rw [p.size _ u.hit.mem]
  calc
    t i = t i*(a i*(b i)^m) := by rw [u.root,mul_one]
    _ = _ := by ring

end
end Voronoi.Leaps
