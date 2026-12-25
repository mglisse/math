import Voronoi.PinnedRadii.Side

/-!
# What a reversal of radius order costs at a common small contact
-/

namespace Voronoi.PinnedRadii

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder Breadth Paths Bundle Chords Copies
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N T X Y U V W O : R3} {a b d m r s c θ τ ε δ σ h t A B C D E H K M R : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {f g : ℕ → ℕ} {w : Finset S.label → ℝ}
variable {β : Type} [Fintype β] {π₀ : β → S.label} {name : S.label → S.label → β}

theorem upper (p : Mixed S c i x y) (q : Mixed S c j x z) (l : Low S c x y i)
    (tiny : ‖S.Q j x‖ ≤ S.d i) (cap : ShortPairs.angle S i j x ≤ 1) (r : S.r j ≤ S.r i) :
    S.r j*slope S x y*ShortPairs.angle S i j x ≤ 20000*S.d i := by
  have t := Opposite.turn p.hit q.hit.mem q.hit.left p.turn cap
    (mul_pos (by norm_num : (0:ℝ) < 256) p.pd)
    (by linarith only [norm_sub_le (S.Q i y) (S.Q j x),p.size _ p.hit.right,tiny,p.pd])
    (by linarith only [side p l,mul_pos p.ps p.pd])
  apply le_of_mul_le_mul_left _ (S.positive_r _ p.mem)
  linarith only [t,mul_le_mul r (span p).2 (ShortPairs.length_pos p.hit).le
    (S.positive_r _ p.mem).le,mul_pos (S.positive_r _ p.mem) p.pd]

theorem lower (p : Mixed S c i x y) (q : Mixed S c j x z) (m : Low S c x z j)
    (d : S.d i ≤ S.d j) (r : 64*S.r j ≤ S.r i) :
    c^2*S.d j ≤ 2*S.r j*slope S x z*ShortPairs.angle S i j x := by
  have e : ‖S.Q j x-S.Q i x‖ ≤ ShortPairs.length S j x z := by
    linarith only [norm_sub_le (S.Q j x) (S.Q i x),p.tiny,q.tiny,(span q).1,
      mul_le_mul_of_nonneg_left d p.pc.le,mul_pos p.pc q.pd]
  have w := ShortPairs.lower q.mem p.mem q.hit.left p.hit.left q.hit.right e r
  rw [norm_sub_rev (normal S j x)] at w
  have g : 0 ≤ ShortPairs.angle S i j x := norm_nonneg _
  change ShortPairs.length S j x z ^ 2 ≤ _ * ShortPairs.angle S i j x at w
  apply le_of_mul_le_mul_left _ q.pd
  linarith only [w,pow_le_pow_left₀ (mul_pos (mul_pos (by norm_num) p.pc) q.pd).le (span q).1 2,
    mul_le_mul_of_nonneg_left (side q m) (mul_nonneg (S.positive_r _ q.mem).le g),
    mul_nonneg (mul_pos (mul_pos q.pd (S.positive_r _ q.mem)) q.ps).le g]

theorem reversal (p : Mixed S c i x y) (q : Mixed S c j x z)
    (l : Low S c x y i) (m : Low S c x z j) (tiny : ‖S.Q j x‖ ≤ S.d i)
    (cap : ShortPairs.angle S i j x ≤ 1) (d : S.d i ≤ S.d j) (r : 64*S.r j ≤ S.r i) :
    c^2*slope S x y*S.d j ≤ 40000*slope S x z*S.d i := by
  have u := upper p q l tiny cap (by linarith only [r,S.positive_r _ q.mem])
  linarith only [mul_le_mul_of_nonneg_left u q.ps.le,
    mul_le_mul_of_nonneg_left (lower p q m d r) p.ps.le]

end
end Voronoi.PinnedRadii
