import Voronoi.PinnedRadii.Reverse

/-!
# Converting aperture comparisons into arbitrarily large jumps of radius
-/

namespace Voronoi.PinnedRadii

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder Breadth Paths Bundle Chords Copies
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N T X Y U V W O : R3} {a d m r s c θ τ ε δ σ h t A B C D E H K M R : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {f g : ℕ → ℕ} {w : Finset S.label → ℝ}
variable {β : Type} [Fintype β] {π₀ : β → S.label} {name : S.label → S.label → β}
variable {D L : ℝ}

theorem radius (p : Mixed S c i x y) (f : 201*S.d i < S.r i) :
    S.r i*aperture S i ≤ 2*S.d i := by
  have a : ‖S.X i-S.Q i x‖ = S.r i := (S.s.mark _ p.mem).radius _ p.hit.left
  have g : S.r i ≤ 2*‖S.X i‖ := by
    linarith only [a,f,Soft.tiny p,norm_sub_le (S.X i) (S.Q i x),p.pd]
  linarith only [mul_le_mul_of_nonneg_right g p.ap.le,p.spread]

namespace Boost
variable (b : Boost c B A K R D L)
include b

theorem grow (p : Mixed S c i x y) (q : Mixed S c j x z) (f : 201*S.d i < S.r i)
    (g : R*S.d i ≤ S.d j) (h : aperture S j ≤ D*aperture S i) :
    64*L*S.r i ≤ S.r j := by
  apply le_of_mul_le_mul_right _ (mul_pos b.pd' p.ap)
  have t := mul_le_mul (Soft.center q) h q.ap.le (mul_pos (by norm_num) (S.positive_r _ q.mem)).le
  linarith only [t,q.spread,g,mul_le_mul_of_nonneg_right b.gain p.pd.le,
    mul_le_mul_of_nonneg_left (radius p f) (mul_pos b.lt b.pd').le]

theorem low (p : LowPair S c i j x y x) (f : 201*S.d i < S.r i)
    (g : R*S.d i ≤ S.d j) : 64*L*S.r i ≤ S.r j := by
  apply b.grow p.first p.last f g
  apply le_of_mul_le_mul_left _ (mul_pos (pow_pos b.pc 2) p.first.pd)
  have n := b.le p.first.pd p.last.pd g
  have k := pow_le_pow_of_le_one b.pc.le b.cap (by decide : 2 ≤ 3)
  have u := p.forward.1
  change c^2*(S.d j*aperture S j) ≤ 10000*mass S i at u
  have w : 10000 ≤ c^2*D := by
    linarith only [b.factor,mul_le_mul_of_nonneg_right k b.pd'.le]
  unfold mass at u
  linarith only [u,mul_le_mul_of_nonneg_right n (mul_pos (pow_pos b.pc 2) p.last.ap).le,
    mul_le_mul_of_nonneg_right w (mul_pos p.first.pd p.first.ap).le]

theorem high (p : HighPair S c i j x y) (f : 201*S.d i < S.r i)
    (g : R*S.d i ≤ S.d j) : 64*L*S.r i ≤ S.r j := by
  apply b.grow p.first p.last f g
  apply le_of_mul_le_mul_left _ b.pc
  have k : c^3 ≤ c := pow_le_of_le_one b.pc.le b.cap (by decide : (3:ℕ) ≠ 0)
  linarith only [p.late,mul_le_mul_of_nonneg_right k (mul_pos b.pd' p.first.ap).le,
    mul_le_mul_of_nonneg_right b.factor p.first.ap.le,p.first.ap]

end Boost

end
end Voronoi.PinnedRadii
