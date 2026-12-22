import Voronoi.Bundle.Thin

/-!
# A mass stable along one edge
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

def Restricted (S : Sample R3 χ) (c θ E : ℝ) (i : Finset S.label) :=
  100*cone (16/c)*E ≤ c^2*θ*S.d i

def thinRatio (c : ℝ) := 50001/c^2

theorem thinRatio_ge (p : 0 < c) (k : c ≤ 1) : 1 ≤ thinRatio c := by
  rw [thinRatio,le_div_iff₀ (pow_pos p 2)]
  linarith only [pow_le_pow_left₀ p.le k 2]

namespace Thin
variable (p : Thin S c θ E i x y) (t : Thin S c θ E j u v)
include p

theorem qp : 0 < cone (16/c) := cone_pos (div_pos (by norm_num) p.pc)

include t
theorem travel (a : Restricted S c θ E i) (b : Restricted S c θ E j)
    (cap : ‖view S i-view S j‖ ≤ 1) :
    4*E*‖view S i-view S j‖ ≤ c^2/25*(mass S i+mass S j) := by
  apply le_of_mul_le_mul_left _ p.pt
  unfold Restricted at a b
  unfold mass
  linarith only [mul_le_mul_of_nonneg_left (p.distance t cap) p.offset_nonneg,
    mul_le_mul_of_nonneg_right a p.ap.le,mul_le_mul_of_nonneg_right b t.ap.le]

theorem large_aim (a : Restricted S c θ E i) (b : Restricted S c θ E j)
    (cap : ‖view S i-view S j‖ ≤ 1) {z : S.label}
    (l : z ∈ i) (v₀ : ‖(S.L z).p‖ ≤ E) :
    ‖S.X j‖*aim S j z^2 ≤ 50001*(mass S i+mass S j) := by
  have d := p.travel t a b cap
  have k := cost p.toPose t.toPose l t.hit.left (v₀.trans t.limit) (t.left.trans p.limit)
    v₀ t.left
  linarith only [d,k,mul_le_mul_of_nonneg_right (pow_le_pow_left₀ p.pc.le p.cap 2)
    (add_nonneg p.ma.le t.ma.le),p.ma,t.ma]

omit t in
theorem same (z : Thin S c θ E j x y)
    (a : Restricted S c θ E i) (b : Restricted S c θ E j)
    (cap : ‖view S i-view S j‖ ≤ 1) :
    mass S i ≤ thinRatio c * mass S j := by
  have d := p.travel z a b cap
  rw [thinRatio,div_mul_eq_mul_div,le_div_iff₀ (pow_pos p.pc 2)]
  linarith only [d,p.offset_pos,z.offset_le,drift _ _ (view S i) (view S j) p.left p.right,
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ p.pc.le p.cap 2) z.ma.le,
    mul_pos (pow_pos p.pc 2) p.ma,z.ma]

theorem projection_at_end (a : Restricted S c θ E i) (b : Restricted S c θ E j)
    (cap : ‖view S i-view S j‖ ≤ 1)
    {z : S.label} (l : z ∈ i) (v₀ : ‖(S.L z).p‖ ≤ E)
    (large : 1 ≤ B) (size : mass S j ≤ B*mass S i) :
    S.d j * aim S j z ≤ 400*B*mass S i := by
  have e : 0 < B := one_pos.trans_le large
  have cost := p.large_aim t a b cap l v₀
  have ub : ‖S.X j‖*aim S j z^2 ≤ 100002*(B*mass S i) := by
    linarith only [cost,size,le_mul_of_one_le_left p.ma.le large]
  apply le_of_sq_le_sq _ (by have := p.ma; positivity)
  have f := mul_le_mul size ub (mul_nonneg t.length.le (sq_nonneg _)) (mul_pos e p.ma).le
  rw [mul_pow (S.d j),← t.moment]
  linarith only [f,sq_nonneg (B*mass S i)]

end Thin

end
end Voronoi.Bundle
