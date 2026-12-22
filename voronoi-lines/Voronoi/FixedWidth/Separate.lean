import Voronoi.FixedWidth.Length

/-!
# The pressure jump and the two separation tests
-/

namespace Voronoi.FixedWidth

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v : S.label}
variable {N O Z X Y U V Q W : R3} {b d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {w : Finset S.label → ℝ}
variable {f : ℕ → ℕ}
variable {N₀ : ℕ}
variable {z z' : S.label}
open Breadth
variable {t a : Finset S.label → ℝ}
variable {m l₀' : ℕ}
variable {tag : Keys S n} {axis : Fin n → R3}
variable {C₀ : Finset (Finset S.label × S.label)} {p₀ p₁ p₂ : Finset S.label × S.label}

variable {root : Finset S.label → Finset S.label}
open Paths

theorem pressure_pos (ph : 0 < H) (pd : 0 < d) : 0 < pressure H d := by
  unfold pressure
  positivity

theorem strong (ph : 0 < H) (pd : 0 < d) (low : 64000*H ≤ d) :
    32000*d ≤ pressure H d := by
  unfold pressure
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2),le_div_iff₀ ph]
  linarith only [mul_le_mul_of_nonneg_right low pd.le]

theorem jump (p : Setup c ε η J) (ph : 0 < H) (pd : 0 < d)
    (low : 2*d ≤ D) (big : 10000000000000000*J*d ≤ η*D) :
    Scales.Jump η (pressure H d) (pressure H D) := by
  have v : 0 < D := by linarith only [pd,low]
  have z : 10000000000000000*d ≤ η*D := by
    linarith only [big,pd,mul_le_mul_of_nonneg_right p.high pd.le]
  unfold Scales.Jump Scales.meshSize pressure
  field_simp
  linarith only [mul_le_mul_of_nonneg_right z v.le,mul_le_mul_of_nonneg_right low pd.le,
    sq_pos_of_pos pd]

namespace Data
variable (p : Data S c ε η J H δ a t)
include p

theorem jumps (m : i ∈ S.M) (l : j ∈ S.M) (g : 2*S.d i ≤ S.d j)
    (pd : 0 < d) (ed : d ≤ S.d i) (eD : fraction δ*S.d j ≤ D) (low : 2*d ≤ D) :
    Scales.Jump η (pressure H d) (pressure H D) :=
  jump p.setup p.pos pd low
    ((mul_le_mul_of_nonneg_left ed (mul_pos (by norm_num) p.setup.jp).le).trans
      ((p.gap _ m _ l g).trans (mul_le_mul_of_nonneg_left eD p.setup.ph.le)))

/-- The extra factor from shrinking the diameter is paid twice when
the comparison of lengths is squared. -/
theorem affordable (m : i ∈ S.M) (l : j ∈ S.M) (g : 2*S.d i ≤ S.d j)
    (pd : 0 < d) (ed : d ≤ S.d i) :
    2*(J*d) ≤ δ*S.d j ∧ 256*(J*pressure H d) ≤ δ*travel H δ (S.d j) := by
  have f := mul_pos p.pf (S.positive_d _ l)
  have a : J*d ≤ fraction δ*S.d j := by
    linarith only [mul_le_mul_of_nonneg_left ed p.setup.jp.le,
      p.gap _ m _ l g,mul_le_mul_of_nonneg_right p.setup.hc f.le,
      mul_pos p.setup.jp (S.positive_d _ m)]
  have b : d ≤ fraction δ*S.d j := by
    linarith only [pd,mul_le_mul_of_nonneg_right p.setup.high pd.le,a]
  have q := mul_le_mul a b pd.le f.le
  unfold fraction at a q
  refine ⟨by linarith only [a,mul_pos p.setup.jp pd],?_⟩
  have h := p.pos
  unfold pressure travel fraction
  field_simp
  linarith only [q,mul_pos p.setup.jp (sq_pos_of_pos pd)]

end Data

end
end Voronoi.FixedWidth
