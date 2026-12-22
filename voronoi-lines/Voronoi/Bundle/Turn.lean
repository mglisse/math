import Voronoi.Bundle.Chord

/-!
# A change of view on a fixed transverse scale
-/

namespace Voronoi.Bundle

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v : S.label}
variable {N T X Y U V : R3} {a b d m r s c θ τ ε δ σ h A B C D E H K M R : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {f g : ℕ → ℕ} {w : Finset S.label → ℝ}

def turnCost (c : ℝ) := 2000000 / c

theorem turn_pos (p : 0 < c) : 0 < turnCost c := by unfold turnCost; positivity

theorem product (p : Pose S i) (ph : 0 ≤ h) (e : h ≤ S.d i) (z : ℝ) :
    256*h*z ≤ ‖S.X i‖ * z^2 + 16384*mass S i := by
  apply le_of_mul_le_mul_left _ p.length
  rw [mul_add,mul_left_comm _ (16384:ℝ),p.moment]
  linarith only [sq_nonneg (‖S.X i‖ * z - 128*h),pow_le_pow_left₀ ph e 2]

namespace Chord
variable (p : Chord S c θ h i x y) (t : Chord S c θ h j u v)
include p

theorem h_aim (hx : x ∈ i) : h*aim S i x ≤ 201*mass S i := by
  have k := p.projection hx
  unfold mass
  linarith only [mul_le_mul_of_nonneg_left k p.ph.le,
    mul_le_mul_of_nonneg_right p.wide p.ap.le]

include t
theorem h_aim_other :
    c*h*aim S j x ≤ 300*(mass S i+mass S j)+c*h/64*‖view S i-view S j‖ := by
  have a := cost p.toPose t.toPose p.hit.left t.hit.left
    (p.left.trans t.wide) (t.left.trans p.wide) p.left t.left
  have b := product t.toPose p.ph.le t.wide (aim S j x)
  linarith only [mul_le_mul_of_nonneg_left (le_trans b
    (add_le_add_left a (16384 * mass S j))) p.pc.le,
    mul_le_mul_of_nonneg_right p.cap (add_nonneg p.ma.le t.ma.le),
    mul_pos p.pc p.ma, t.ma,p.ma]

theorem distance (a : close S c h x u) (b : close S c h y v)
    (cap : ‖view S i-view S j‖ ≤ 1) :
    h*‖view S i-view S j‖ ≤ turnCost c*(mass S i+mass S j) := by
  have l := bearing (mul_pos p.pc p.ph) (S.L x).unit p.apart p.transverse
    p.unit t.unit cap
  change _ ≤ 8*(c*h*(aim S i x + aim S j x)+_+_) at l
  have hx := (mul_le_mul_of_nonneg_left (p.h_aim p.hit.left) p.pc.le).trans (by
    linarith only [mul_le_mul_of_nonneg_right p.cap p.ma.le] :
       c*(201 * mass S i) ≤ 201 * mass S i)
  unfold turnCost
  rw [div_mul_eq_mul_div,le_div_iff₀ p.pc]
  linarith only [l,hx,p.offset,p.at_other t a b,p.h_aim_other t,p.ma,t.ma]

theorem station_sq (a : close S c h x u) (b : close S c h y v)
    (cap : ‖view S i-view S j‖ ≤ 1) {z : S.label}
    (m : z ∈ i) (o : ‖(S.L z).p‖ ≤ h) :
    ‖S.X j‖*(aim S j z)^2 ≤ (50000+4*turnCost c)*(mass S i+mass S j) := by
  have k := cost p.toPose t.toPose m t.hit.left
    (o.trans t.wide) (t.left.trans p.wide) o t.left
  linarith only [k,p.distance t a b cap]

end Chord

end
end Voronoi.Bundle
