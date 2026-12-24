import Voronoi.Chords.Volume
import Voronoi.Chords.Arm

/-!
# The normal component after removing the line direction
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

theorem volume_leg (d : 0 < arm S x z) :
    volume S x z = arm S x z*|triple (S.L x).u (ray S x z) (S.L z).u| := by
  have eq : triple (S.L x).u (S.L z).u (leg S x z) =
      triple (S.L x).u (S.L z).u ((S.L z).p-(S.L x).p) := by
    rw [leg,Site.foot,Site.atStation,triple_sub,triple_sub,triple_add,triple_scale]
    simp only [triple,dot_cross_self,mul_zero,add_zero]
  have e : leg S x z = arm S x z • ray S x z := Frame.dir_eq d
  rw [volume,← eq,e,triple_scale,abs_mul,abs_of_pos d,
    triple_perm,triple_swap,abs_neg,triple_perm,triple_perm]

theorem normal_value (a : ‖U‖ = 1) (b : ‖V‖ = 1) (t₀ : ‖X‖ = 1)
    (l : |inner ℝ U V| ≤ 1/2) (u : |inner ℝ U X| ≤ 1/10) (v : |inner ℝ V X| ≤ 1/10) :
    1/2 ≤ |triple U V X| ∧ |triple U V X| ≤ 2 := by
  have k := triple_dot a b X X
  rw [real_inner_self_eq_norm_sq,t₀,one_pow,mul_one] at k
  have w := mul_le_mul l (mul_le_mul u v (abs_nonneg _) (by norm_num)) (by positivity)
    (by norm_num)
  rw [← abs_mul,← abs_mul] at w
  have p := pow_le_pow_left₀ (abs_nonneg _) l 2
  have q := pow_le_pow_left₀ (abs_nonneg _) u 2
  have r := pow_le_pow_left₀ (abs_nonneg _) v 2
  rw [sq_abs] at p q r
  constructor
  · apply le_of_sq_le_sq _ (abs_nonneg _)
    rw [sq_abs]
    linarith only [k,p,q,r,(abs_le.mp w).1]
  apply le_of_sq_le_sq _ (by norm_num)
  rw [sq_abs]
  linarith only [k,sq_nonneg (inner ℝ U V),sq_nonneg (inner ℝ U X),sq_nonneg (inner ℝ V X),
    (abs_le.mp w).2]

theorem det_control (a : ‖U‖ = 1) (b : ‖V‖ = 1) (t₀ : ‖W‖ = 1)
    (d : inner ℝ V W = 0) (u : |inner ℝ U X| ≤ r) (v : |inner ℝ U V| * |inner ℝ V X| ≤ r) :
    |triple U V W * triple U V X - (1-inner ℝ U V^2)*inner ℝ W X| ≤ 2*r := by
  rw [triple_dot a b,d]
  have small := abs_real_inner_le_norm U W
  rw [a,t₀,one_mul] at small
  have m := mul_le_mul small u (abs_nonneg _) zero_le_one
  have n := mul_le_mul small v (by positivity) zero_le_one
  rw [← abs_mul,one_mul] at m
  rw [← abs_mul,← abs_mul,one_mul] at n
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp m).2,(abs_le.mp n).1],
    by linarith only [(abs_le.mp m).1,(abs_le.mp n).2]⟩

theorem det_estimate (a : ‖U‖ = 1) (b : ‖V‖ = 1) (t₀ : ‖W‖ = 1) (e : ‖X‖ = 1)
    (d : inner ℝ V W = 0) (l : |inner ℝ U V| ≤ 1/2)
    (u : |inner ℝ U X| ≤ c/10*r) (v : |inner ℝ U V| * |inner ℝ V X| ≤ c/10*r)
    (ux : |inner ℝ U X| ≤ 1/10) (vx : |inner ℝ V X| ≤ 1/10)
    (w : 3*c*r ≤ |inner ℝ W X|) (h : |inner ℝ W X| ≤ 201*r) (pc : 0 < c) (sc : c ≤ 1)
    (p : 0 < r) :
    c*r ≤ |triple U V W| ∧ |triple U V W| ≤ 500*r := by
  have g := det_control a b t₀ d u v
  obtain ⟨i,j⟩ := normal_value a b e l ux vx
  have z := pow_le_pow_left₀ (abs_nonneg _) l 2
  rw [sq_abs] at z
  have low : 3/4 ≤ 1-inner ℝ U V^2 := by linarith only [z]
  have high : 1-inner ℝ U V^2 ≤ 1 := by linarith only [sq_nonneg (inner ℝ U V)]
  have q : 0 ≤ 1-inner ℝ U V^2 := by linarith only [low]
  have mid := abs_sub_abs_le_abs_sub (triple U V W * triple U V X)
    ((1-inner ℝ U V^2)*inner ℝ W X)
  have rev := abs_sub_abs_le_abs_sub ((1-inner ℝ U V^2)*inner ℝ W X)
    (triple U V W * triple U V X)
  rw [abs_sub_comm] at rev
  have s := mid.trans g
  have t := rev.trans g
  rw [abs_mul,abs_mul,abs_of_nonneg q] at s t
  constructor
  · linarith only [t,mul_le_mul low w (by positivity) q,
      mul_le_mul_of_nonneg_left j (abs_nonneg (triple U V W)),mul_pos pc p]
  linarith only [s,mul_le_mul high h (abs_nonneg _) zero_le_one,
    mul_le_mul_of_nonneg_left i (abs_nonneg (triple U V W)),mul_le_mul_of_nonneg_right sc p.le,p]

end
end Voronoi.Chords
