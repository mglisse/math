import Voronoi.Soft.View

/-!
# A usable length independent of the short chord width
-/

namespace Voronoi.Soft

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {a t : Finset S.label → ℝ}
open Breadth Paths Copies SpatialTree
open ShortPairs
variable {w : Finset S.label → ℝ}

/-- The selected direction is measured at the short pair. Its usable
length H is a fixed multiple of the *whole* transverse width. -/
structure Lever (S : Sample R3 χ) (a : Finset S.label → ℝ) (K M s H : ℝ)
    (i : Finset S.label) (x u : S.label) : Prop extends Chord S a K i x u where
  scale : H = M*(a i*S.d i)
  large : 1 ≤ M
  top : H ≤ S.d i
  cover : size S i x u ≤ H
  short : ShortPairs.length S i x u ≤ s
  small : 10000*M*K*s ≤ S.d i

namespace Lever
variable (b : Lever S a K M s H i x u)
include b

theorem posH : 0 < H := b.wide.trans_le b.cover
theorem posM : 0 < M := zero_lt_one.trans_le b.large
theorem ps : 0 < s := b.pos.trans_le b.short
theorem room : 10000*K*s ≤ S.d i := by
  linarith only [b.small,mul_le_mul_of_nonneg_right b.large (mul_pos b.pk b.ps).le]

theorem budget : S.r i*H*error S i x u s ≤ S.d i^2 := by
  rw [b.scale,error,← mul_div_assoc,div_le_iff₀ b.wide]
  have z := mul_le_mul_of_nonneg_right b.width (mul_pos (mul_pos b.posM b.ps) b.pd).le
  have v := congrArg (fun w => M*a i*s*S.d i*w) (rate_mul b.hit)
  dsimp only at v
  linarith only [z,v,mul_le_mul_of_nonneg_right b.small (mul_pos b.pd b.wide).le,
    mul_pos (sq_pos_of_pos b.pd) b.wide]

theorem err (p : Chords.Mixed S c i x y) : error S i x u s ≤ 2*mass S i/H := by
  rw [le_div_iff₀ b.posH]
  apply le_of_mul_le_mul_left _ p.length
  have e := (abs_nonneg _).trans (b.on b.short)
  rw [mul_left_comm _ (2:ℝ),p.moment]
  linarith only [b.budget,mul_le_mul_of_nonneg_right (center p) (mul_nonneg e b.posH.le)]

theorem arm (p : Chords.Mixed S c i x y) : Chords.ArmTest S i x (axis S i x u) H := by
  refine ⟨b.posH,by linarith only [b.top,p.pd],b.unit,b.perp,?_⟩
  have e := (b.on b.short).trans (b.err p)
  have f := abs_le.mp (dot_change p b.unit)
  have k : aperture S i ≤ mass S i/H := by
    rw [le_div_iff₀ b.posH,mul_comm]
    exact mul_le_mul_of_nonneg_right b.top p.ap.le
  rw [mul_div_assoc] at e ⊢
  exact abs_le.mpr ⟨by linarith only [f.1,(abs_le.mp e).1,k,p.ap],
    by linarith only [f.2,(abs_le.mp e).2,k,p.ap]⟩

end Lever

end
end Voronoi.Soft
