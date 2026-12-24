import Voronoi.Axial.Bias

/-!
# Increasing score difference through every tie
-/

namespace Voronoi.Axial

open Exponent
open scoped Classical
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {f : Frame E} {i j k l : Site E}
variable {u v w p q z X Y Z U V : E}
variable {a b c d e g h m n x y s t r R D H J K L M A B C α β γ ε η θ τ σ δ ρ : ℝ}

namespace Pair
variable (P : Pair f t ρ s η ε i j)
include P

theorem squeeze (st : f.Stable (i.p-j.p) t)
    (up : ρ ≤ R) (Q : Pair f t r y η ε i j) (uq : r ≤ R)
    (hi : j.score (point f t ρ s) ≤ i.score (point f t ρ s))
    (lo : i.score (point f t r y) ≤ j.score (point f t r y)) :
    η*‖i.p-j.p‖ ≤ 8*ε*R*view f t (i.u-j.u) ∧
      η*|view f t (i.p-j.p)| ≤ 3*ε*R*t*view f t (i.u-j.u) := by
  have g := P.bracket up Q uq hi lo
  have u := mul_le_mul_of_nonneg_left (P.offset st) P.ph.le
  have v := mul_pos (mul_pos P.toStrip.pe P.pt) P.positive
  have w := mul_le_mul_of_nonneg_right (P.small.trans P.tiny) (mul_pos P.pr v).le
  have k := mul_le_mul_of_nonneg_right up v.le
  have d := mul_le_mul_of_nonneg_right P.tiny
    (mul_nonneg (mul_pos P.ph P.pt).le (norm_nonneg (i.p-j.p)))
  have a : η*‖i.p-j.p‖ ≤ 8*ε*R*view f t (i.u-j.u) := by
    apply le_of_mul_le_mul_left _ P.pt
    linarith only [g,u,w,k,d,mul_pos P.pr v]
  refine ⟨a,?_⟩
  linarith only [g,d,mul_le_mul_of_nonneg_left a P.pt.le,mul_pos (P.pr.trans_le up) v]

theorem width (st : f.Stable (i.p-j.p) t)
    (eq : i.score (point f t ρ s) = j.score (point f t ρ s)) :
    η*size f t ρ s i j ≤ 12*ε*ρ*view f t (i.u-j.u) := by
  have a := (P.squeeze st le_rfl P le_rfl eq.ge eq.le).1
  linarith only [P.length,a]

theorem up (st : f.Stable (i.p-j.p) t)
    (eq : i.score (point f t ρ s) = j.score (point f t ρ s)) :
    ρ * view f t (i.u-j.u) / 2 < inner ℝ (chord f t ρ s i j) f.e := by
  have a := P.width st eq
  unfold size at a
  linarith only [a,(abs_le.mp P.axial).1,mul_le_mul_of_nonneg_right P.tiny (mul_pos P.pr P.positive).le,
    mul_pos P.pr P.positive,mul_pos (mul_pos P.ph P.pr) P.positive]

theorem upper : ‖chord f t ρ s i j‖ ≤ 2*size f t ρ s i j := by
  have a := norm_le_norm_sub_add (chord f t ρ s i j) (gap i j s + (ρ*view f t (i.u-j.u)) • f.e)
  have b := norm_add_le (gap i j s) ((ρ*view f t (i.u-j.u)) • f.e)
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (mul_pos P.pr P.positive),f.norme,mul_one] at b
  have v := a.trans (add_le_add P.diff_size b)
  rw [← size] at v
  linarith only [v,mul_le_mul_of_nonneg_right P.tiny P.pos.le,P.pos]

theorem sweep (st : f.Stable (i.p-j.p) t)
    (eq : i.score (point f t ρ s) = j.score (point f t ρ s))
    (near : ‖u-f.e‖ ≤ η) : 0 < inner ℝ (chord f t ρ s i j) u := by
  have g := (abs_real_inner_le_norm (chord f t ρ s i j) (u-f.e)).trans
    (mul_le_mul P.upper near (norm_nonneg _) (by have := P.pos; positivity))
  rw [inner_sub_right] at g
  linarith only [(abs_le.mp g).1,P.width st eq,P.up st eq,
    mul_le_mul_of_nonneg_right P.tiny (mul_pos P.pr P.positive).le,mul_pos P.pr P.positive]

end Pair

end
end Voronoi.Axial
