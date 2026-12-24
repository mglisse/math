import Voronoi.Chords.Second

/-!
# The other direction of the transverse length comparison
-/

namespace Voronoi.Chords

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse Bundle Copies
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N T X Y U V W O : R3} {a b d m r s c θ τ ε δ σ h t A B C D E H K M R : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {f g : ℕ → ℕ} {w : Finset S.label → ℝ}
variable {β : Type} [Fintype β] {π₀ : β → S.label} {name : S.label → S.label → β}

namespace HighRow
variable (p : HighRow S c B A i j k x y)
include p

theorem small_turn (h : z ∈ i) (d : x ≠ z) :
    slope S x z * change S i j ≤ c*aperture S i := by
  have t := p.tiny_slope h d
  have a : c^7 ≤ c^2 := pow_le_pow_of_le_one p.size.pc.le p.size.cap (by decide)
  have w : 1000000000*slope S x z*S.d j ≤ c^2*width S x y := by
    linarith only [t,mul_le_mul_of_nonneg_right a p.start.first.pw.le,
      mul_nonneg (slope_nonneg S x z) p.start.last.pd.le]
  have b := mul_le_mul_of_nonneg_left p.start.turns.2 (slope_nonneg S x z)
  unfold mass at b
  apply le_of_mul_le_mul_left _ p.start.first.pw
  have e := mul_le_mul_of_nonneg_left p.start.late (mul_pos p.size.pc p.start.first.pw).le
  linarith only [b,e,mul_le_mul_of_nonneg_right w p.start.last.ap.le]

theorem still (h : z ∈ i) (d : x ≠ z) :
    c^2*aperture S j ≤ 500*aim S j z := by
  have w : aim S i z ≤ aim S i x + aim S j z + aim S j x + slope S x z * change S i j :=
    travel_angle S i j z x
  have a : aim S j x ≤ c*aperture S i/10 := by
    have r : aim S j x ≤ c^2/10000*aperture S j := by
      apply le_of_mul_le_mul_left _ p.start.last.length
      rw [p.start.last.station,mul_left_comm,p.start.last.spread]
      exact ((S.L x).sizes _).2.trans p.late
    linarith only [r,mul_le_mul_of_nonneg_left p.start.late p.size.pc.le,
      mul_pos p.size.pc p.start.first.ap]
  linarith only [mul_le_mul_of_nonneg_left p.start.late p.size.pc.le,a,w,(p.partner h d).large,
    p.start.first.small,p.small_turn h d,mul_pos p.size.pc p.start.first.ap]

theorem budget : 10000000000000000*mass S i ≤ c^4*mass S j := by
  apply le_of_mul_le_mul_left _ p.size.pc
  unfold mass
  linarith only [mul_le_mul_of_nonneg_right p.start_gap p.start.last.ap.le,
    mul_le_mul_of_nonneg_left p.start.early p.start.first.pd.le,
    mul_pos p.start.first.pd p.start.last.ap]

theorem cost_arm (h : z ∈ i) (_d : x ≠ z) :
    4*arm S x z^2/‖S.X j‖ ≤ c^4/10000000*mass S j := by
  rw [div_le_iff₀ p.start.last.length,mul_comm _ ‖S.X j‖,mul_left_comm,p.start.last.moment]
  have a : c^5 ≤ c^4 := pow_le_pow_of_le_one p.size.pc.le p.size.cap (by decide)
  have b : 1000000000000*arm S x z ≤ c^4*S.d j := by
    linarith only [p.start_gap,p.start.first.arm_bound h,mul_le_mul_of_nonneg_right a p.start.last.pd.le,
      p.start.first.pd]
  have g : arm S x z ≤ S.d j := by
    linarith only [b,mul_le_mul_of_nonneg_right (pow_le_one₀ p.size.pc.le p.size.cap (n:=4))
      p.start.last.pd.le,arm_nonneg S x z]
  linarith only [mul_le_mul b g (arm_nonneg S x z) (mul_pos (pow_pos p.size.pc 4) p.start.last.pd).le,
    sq_nonneg (arm S x z)]

theorem arm_lower (h : z ∈ i) (d : x ≠ z) :
    c^4*width S x y ≤ 100000000000000*arm S x z := by
  have t := (p.all z h d).1.test p.start.first p.start.last p.late
  have g := mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (mul_pos (pow_pos p.size.pc 2) p.start.last.ap).le (p.still h d) 2) p.start.last.length.le
  rw [mul_pow,mul_pow,← pow_mul,show (2:ℕ)*2=4 by decide,mul_left_comm,dist_sq p.start.last.toPose] at g
  have e : c^4*mass S j ≤ 2000000*arm S x z*change S i j := by
    linarith only [g,p.budget,t,p.cost_arm h d,p.start.first.ma]
  apply le_of_mul_le_mul_right _ p.start.last.ma
  linarith only [mul_le_mul_of_nonneg_right e p.start.first.pw.le,
    mul_le_mul_of_nonneg_left p.start.turns.2 (arm_nonneg S x z),mul_nonneg (arm_nonneg S x z) p.start.last.ma.le]

theorem arm_pos (h : z ∈ i) (d : x ≠ z) : 0 < arm S x z :=
  pos_of_mul_pos_right
    ((mul_pos (pow_pos p.size.pc 4) p.start.first.pw).trans_le (p.arm_lower h d)) (by norm_num)

end HighRow

end
end Voronoi.Chords
