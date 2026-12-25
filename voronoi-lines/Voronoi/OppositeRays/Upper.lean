import Voronoi.OppositeRays.Pair

/-!
# A transverse pair controls the effect of a turn on the opposite ray
-/

namespace Voronoi.OppositeRays

open Finset Exponent Exponent.Count Exponent.Nearest ContactOrder Transverse Nearby Breadth TransverseCap
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v : S.label}
variable {N O P Q U V X Y Z : R3} {a b c d t r s ε η δ θ J H A B C D E K M R : ℝ}
variable {n m q : ℕ} {F : Finset (Finset S.label)} {w : Finset S.label → ℝ}
variable {W F' G : R3}

structure Narrow (C ε : ℝ) : Prop where
  large : 1 ≤ C
  pos : 0 < ε
  small : 10^6*C*ε ≤ 1

theorem Narrow.choose (pc : 1 ≤ C) : ∃ ε, Narrow C ε := by
  have p := zero_lt_one.trans_le pc
  exact ⟨1/(10^6*C),pc,by positivity,(mul_div_cancel₀ _ (by positivity : 10^6*C ≠ 0)).le⟩

theorem Narrow.tiny (z : Narrow C ε) : 10^6*ε ≤ 1 := by
  linarith only [mul_le_mul_of_nonneg_right z.large z.pos.le,z.small]

theorem Narrow.cap (z : Narrow C ε) : ε ≤ 1/10 := by linarith only [z.tiny]

theorem Sweep.control (p : Sweep S i j x y U t s ε)
    (z : Narrow C ε) (g : Modulus A C) (tr : Turn S i A)
    (cap : ‖normal S i x-normal S j x‖ ≤ 1) (low : S.r j ≤ 256*S.r i)
    (w : Approx (-U) W s (2*ε)) :
    100 * S.r j * inner ℝ W (normal S j x-normal S i x) ≤ t*s := by
  have b := g.compare p.old p.shared p.new p.left tr cap (by norm_num) low
  rw [norm_sub_rev (normal S i x)] at b
  have up : S.r j*‖normal S j x-normal S i x‖ ≤ 768*C*t := by
    have d : S.d i+‖S.Q j x-S.Q i x‖ ≤ 3*t := by
      linarith only [p.small,p.first.size p.unit (by linarith only [z.cap]),
        mul_le_mul_of_nonneg_right z.cap p.first.pos.le,p.first.pos]
    linarith only [b,mul_le_mul_of_nonneg_left d (zero_le_one.trans z.large)]
  have he := error p.first w (Sight.orth (i:=i) (j:=j) (x:=x) (S:=S))
  have a := mul_pos p.first.pos p.last.pos
  have pc := z.pos
  linarith only [mul_le_mul_of_nonneg_left he (S.positive_r _ p.new).le,
    mul_le_mul_of_nonneg_left up (mul_pos pc p.last.pos).le,
    mul_le_mul_of_nonneg_right z.small a.le,a]

end
end Voronoi.OppositeRays
