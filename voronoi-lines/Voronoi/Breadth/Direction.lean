import Voronoi.Breadth.Along

/-!
# A transverse chord detects the turn of the contact normals
-/

namespace Voronoi.Breadth

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v : S.label}
variable {N O Z T X Y U V Q W : R3} {a b d m r s c θ τ ε δ σ h A B C D E H K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {w : Finset S.label → ℝ}
variable {f : ℕ → ℕ}

theorem coord (p : 0 < ‖X‖) (Y : R3) :
    |inner ℝ Y (Frame.direction X)| * ‖X‖ = |inner ℝ Y X| := by
  rw [mul_comm,← abs_of_pos p,← abs_mul,← real_inner_smul_right,← Frame.dir_eq p]

private theorem sum_bound (u : ‖U‖ = 1) (p : 1 ≤ ‖X+Y‖)
    (b : ‖X-Y‖ ≤ c) (k : |inner ℝ U X| ≤ 4*c) :
    |inner ℝ U (Frame.direction (X+Y))| ≤ 9*c := by
  have v := abs_real_inner_le_norm U (X-Y)
  rw [u,one_mul] at v
  have e : inner ℝ U (X+Y) = 2*inner ℝ U X - inner ℝ U (X-Y) := by
    rw [inner_add_right,inner_sub_right]; ring
  apply le_trans (le_mul_of_one_le_right (abs_nonneg _) p)
  rw [coord (zero_lt_one.trans_le p),e]
  apply le_trans (abs_sub _ _)
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith only [v,k,b]

theorem detect (a : ‖U‖ = 1) (b : ‖V‖ = 1) (n : ‖X‖ = 1) (m : ‖Y‖ = 1)
    (trans : |inner ℝ U V| ≤ 1-100*c)
    (l : inner ℝ U X = 0) (k : |inner ℝ V X| ≤ 4*c)
    (tiny : c ≤ 1) (s : ‖X-Y‖ ≤ c)
    (along₀ : |inner ℝ U (X-Y)| ≤ c*‖X-Y‖) :
    30*c*‖X-Y‖ ≤ |inner ℝ V (X-Y)| := by
  rcases (norm_nonneg (X-Y)).eq_or_lt with z|z
  · rw [← z,mul_zero]
    exact abs_nonneg _
  have orth : inner ℝ (X+Y) (X-Y) = 0 := by
    rw [inner_add_left,inner_sub_right,inner_sub_right,real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq,n,m,real_inner_comm Y X]
    ring
  have large : 1 ≤ ‖X+Y‖ := by
    have e := norm_add_le (X+Y) (X-Y)
    rw [show X+Y+(X-Y) = (2:ℝ) • X by module,norm_smul,n,Real.norm_eq_abs] at e
    norm_num at e
    linarith only [s,e,tiny]
  have h : inner ℝ (Frame.direction (X+Y)) (Frame.direction (X-Y)) = 0 := by
    rw [Frame.direction,Frame.direction,real_inner_smul_left,real_inner_smul_right,orth,mul_zero,
      mul_zero]
  obtain ⟨f,n₁,t,_⟩ := Frame.euclidean.with_axes (Frame.dir_unit (zero_lt_one.trans_le large))
    (Frame.dir_unit z) h 0
  have r := frame_gap f a b
  rw [n₁,t] at r
  have p := z.trans_le s
  have small : |inner ℝ U X| ≤ 4*c := by rw [l,abs_zero]; positivity
  have o : |inner ℝ U (Frame.direction (X-Y))| ≤ c := by
    apply le_of_mul_le_mul_right _ z
    rwa [coord z]
  have big : 30*c ≤ |inner ℝ V (Frame.direction (X-Y))| := by
    linarith only [r,trans,o,sum_bound a large s small,sum_bound b large s k,p]
  rw [← coord z]
  exact mul_le_mul_of_nonneg_right big z.le

end
end Voronoi.Breadth
