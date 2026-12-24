import Voronoi.Chords.Escapes

/-!
# A further winner tested from a later view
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

def Tiny (S : Sample R3 χ) (c : ℝ) (i : Finset S.label) (x : S.label) :=
  ‖S.Q i x‖ ≤ c^2/10000*S.d i

structure Partner (S : Sample R3 χ) (c : ℝ) (i : Finset S.label) (x z : S.label) : Prop where
  hit : S.Hit i x z
  far : 4*c*S.d i ≤ ‖S.Q i z‖
  cap : slope S x z ≤ 1/2

namespace Partner
variable (p : Partner S c i x z)
include p

theorem mixed (m : Mixed S c i x y) (a : Tiny S c i x) (b : 20*arm S x z ≤ c*S.d i) :
    Mixed S c i x z := by
  refine ⟨⟨m.toPose,p.hit,m.pc,m.cap,m.tiny,p.far,?_⟩,by linarith only [p.cap]⟩
  have t : c^2 ≤ c := by simpa [sq] using mul_le_of_le_one_left m.pc.le m.cap
  unfold Tiny at a
  linarith only [offset_arm S x z,((S.L x).sizes _).1.trans a,b,
    mul_le_mul_of_nonneg_right t m.pd.le,mul_pos m.pc m.pd]

theorem test (m : Mixed S c i x y) (n : Mixed S c j x y)
    (a : Tiny S c j x) :
    ‖S.X j‖*aim S j z^2 ≤ 4*arm S x z^2/‖S.X j‖ + c^4/10000000*mass S j +
      400000*mass S i + 4*arm S x z*change S i j := by
  have t := real_inner_le_norm (leg S x z) (view S i-view S j)
  rw [inner_sub_right] at t
  change _ ≤ arm S x z*change S i j at t
  have e : 10*‖S.Q j x‖^2/‖S.X j‖ ≤ c^4/10000000*mass S j := by
    rw [div_le_iff₀ n.length,mul_comm _ ‖S.X j‖,mul_left_comm,n.moment]
    unfold Tiny at a
    linarith only [pow_le_pow_left₀ (norm_nonneg _) a 2]
  linarith only [t,e,(abs_le.mp (win_dot m p.hit.right)).1,apply_score n z]

theorem arm_sq (m : Mixed S c i x y) (n : Mixed S c j x y) (j₀ : Jump c (S.d i) (S.d j)) :
    4*arm S x z^2/‖S.X j‖ ≤ mass S j := by
  rw [div_le_iff₀ n.length,mul_comm _ ‖S.X j‖,n.moment]
  have e : 2*arm S x z ≤ S.d j := by
    have d := pow_le_one₀ m.pc.le m.cap (n:=3)
    unfold Jump at j₀
    linarith only [m.arm_bound p.hit.right,j₀,mul_le_mul_of_nonneg_right d n.pd.le,m.pd]
  linarith only [pow_le_pow_left₀ (mul_nonneg (by norm_num) (arm_nonneg S x z)) e 2]

theorem bound {T₀ : ℝ} (m : Mixed S c i x y) (n : Mixed S c j x y)
    (a : Tiny S c j x) (j₀ : Jump c (S.d i) (S.d j)) (b : 1 ≤ B)
    (big : 10000000*B ≤ c*T₀)
    (early : c^2*mass S i ≤ 10000*mass S j)
    (shift : c^2*arm S x z*change S i j ≤ 1000000000*B*mass S j) :
    aim S j z ≤ T₀ * aperture S j := by
  have bp := one_pos.trans_le b
  have pos := pos_of_mul_pos_right (lt_of_lt_of_le (mul_pos (by norm_num) bp) big) m.pc.le
  have e := pow_le_one₀ m.pc.le m.cap (n:=4)
  have f : ‖S.X j‖*aim S j z^2 ≤ 2*mass S j + 400000*mass S i +
      4*arm S x z*change S i j := by
    linarith only [p.test m n a,p.arm_sq m n j₀,mul_le_mul_of_nonneg_right e n.ma.le,n.ma]
  apply le_of_sq_le_sq _ (mul_pos pos n.ap).le
  apply le_of_mul_le_mul_left _ n.length
  rw [mul_pow,mul_left_comm,dist_sq n.toPose]
  apply le_of_mul_le_mul_left _ (pow_pos m.pc 2)
  have w := pow_le_pow_left₀ (mul_pos (by norm_num) bp).le big 2
  linarith only [mul_le_mul_of_nonneg_left f (sq_nonneg c),early,shift,
    mul_le_mul_of_nonneg_right n.unit_sq n.ma.le,mul_le_mul_of_nonneg_right w n.ma.le,
    mul_le_mul_of_nonneg_right b n.ma.le,mul_le_mul_of_nonneg_right b (mul_pos bp n.ma).le,
    n.ma]

end Partner

end
end Voronoi.Chords
