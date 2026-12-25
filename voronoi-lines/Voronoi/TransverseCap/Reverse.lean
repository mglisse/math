import Voronoi.TransverseCap.Lower

/-!
# A transverse pair rules out the reverse order of radii
-/

namespace Voronoi.TransverseCap

open Finset Exponent Exponent.Count Exponent.Nearest ContactOrder Transverse Nearby Breadth
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v : S.label}
variable {N O P Q U V X Y Z : R3} {a b c d t r s ε η δ θ J H A B C D E K M R : ℝ}
variable {n m q : ℕ} {F : Finset (Finset S.label)} {w : Finset S.label → ℝ}

/-- The constants will be fixed before partitioning the sample. -/
structure Scale (C η : ℝ) : Prop where
  large : 1 ≤ C
  pos : 0 < η
  small : 10^18*C*η ≤ 1

namespace Scale

theorem choose (h : 1 ≤ C) : ∃ η, Scale C η := by
  have pc := zero_lt_one.trans_le h
  exact ⟨1/(10^18*C),h,by positivity,(mul_div_cancel₀ _ (by positivity : 10^18*C ≠ 0)).le⟩

variable (p : Scale C η)
include p

theorem tiny : 10^18*η ≤ 1 := by
  linarith only [mul_le_mul_of_nonneg_right p.large p.pos.le,p.small]

theorem cap : η ≤ 1 := by linarith only [p.tiny]

theorem rare (pd : 0 < D) (s : d ≤ η*D) (l : t ≤ η*D) : 4000*C*(d+t) < D := by
  have a := zero_lt_one.trans_le p.large
  linarith only [pd,mul_le_mul_of_nonneg_right p.small pd.le,
    mul_le_mul_of_nonneg_left (add_le_add s l) a.le]

theorem close (pd : 0 < D) (l : t ≤ η*D) : 10^15*t ≤ D := by
  linarith only [l,pd,mul_le_mul_of_nonneg_right p.tiny pd.le]

end Scale

/-- A large turn at a contact pinned close to a much larger mark is
incompatible with a small transverse patch at this same contact. -/
theorem exclude (p : Scale C η) (g : Modulus A C)
    (m : i ∈ S.M) (mx : x ∈ i) (n : j ∈ S.M) (my : y ∈ j)
    (tr : Turn S i A) (a : Loan S η D j k) (cap : ‖normal S i x-normal S j y‖ ≤ 1)
    (size : S.d i ≤ η*D) (near : ‖S.Q j y-S.Q i x‖ ≤ η*D)
    (gap : 10^8*S.r j ≤ S.r i) : False := by
  have pd := (S.positive_d _ n).trans_le a.large
  have z := lower n my m mx a p.pos p.tiny
    (by rw [norm_sub_rev]; exact p.close pd near) gap
  rw [norm_sub_rev] at z
  have hi := g m mx n my tr cap (show S.r j ≤ S.r i by
    linarith only [gap,S.positive_r _ n]) le_rfl
  linarith only [z,hi,p.rare pd size near]

theorem same (p : Scale C η) (g : Modulus A C)
    (m : i ∈ S.M) (mx : x ∈ i) (n : j ∈ S.M) (my : y ∈ j)
    (tr : Turn S i A) (cap : ‖normal S i x-normal S j y‖ ≤ 1)
    (size : S.d i ≤ D) (near : ‖S.Q j y-S.Q i x‖ ≤ η*D)
    (band : Guard.band S i = Guard.band S j) :
    max ‖S.Q i x-S.Q j y‖ (S.r i*‖normal S i x-normal S j y‖) < 10*C*D := by
  have r := within_band m n band
  have pd := (S.positive_d _ m).trans_le size
  have c := zero_lt_one.trans_le p.large
  have l := near.trans (mul_le_of_le_one_left pd.le p.cap)
  refine max_lt ?_ ?_
  · rw [norm_sub_rev]
    linarith only [l,pd,mul_le_mul_of_nonneg_right p.large pd.le]
  have low := g m mx n my tr cap
    (show S.r i/2 ≤ S.r i by linarith only [S.positive_r _ m])
    (by linarith only [r])
  linarith only [low,mul_le_mul_of_nonneg_left (add_le_add size l) c.le,mul_pos c pd]

end
end Voronoi.TransverseCap
