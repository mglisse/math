import Voronoi.ContactOrder.Altitude

/-!
# Uniform estimates in the chart for one group of chords
-/

namespace Voronoi.ContactOrder

open Finset Exponent Exponent.Count Nearest Budget
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j l : Finset S.label} {x y : S.label}
variable {b n k q L C h m : ℕ} {R K ε s t d r δ η : ℝ}
open Endpoint Timeline
variable {H F : Finset (Edge S)} {e w z : Edge S} {a : Bool} {P : ListData S b K} {k' : Fin b}
open Height
variable {B : Scale R3} {X Y N T : R3}

structure Narrow (P : ListData S b K) (H : Finset (Edge S)) (L : ℕ) (η : ℝ)
    (B : Scale R3) : Prop extends Far P H L η where
  low : ∀ e ∈ H, 4*B.D ≤ P.D e
  high : ∀ e ∈ H, P.D e ≤ 8*B.D
  vertical : ∀ e ∈ H, ∀ a, ‖P.N e a-B.N‖ ≤ 9*B.D

namespace Narrow
variable (u : Narrow P H L η B)
include u

theorem sub (d : F ⊆ H) : Narrow P F L η B :=
  ⟨u.toFar.sub d,fun _ h => u.low _ (d h),fun _ h => u.high _ (d h),
    fun _ h => u.vertical _ (d h)⟩

theorem pick {n : ℕ} (p : 0 < n) (f : Fin n ↪o Fin b) : Narrow (P.pick f) H L η B :=
  ⟨u.toFar.pick p f,u.low,u.high,u.vertical⟩

theorem view (v : e ∈ H) (a) : ‖B.chart (P.N e a)‖ ≤ 10 :=
  (near_normal (u.vertical _ v a)).trans_eq (by norm_num)

theorem direction (v : e ∈ H) (a) : ‖B.v (S.L (site e a))‖ ≤ 10 :=
  (Scale.direction_size (tilt (u.vertical _ v a))).trans_eq (by norm_num)

theorem residuals (v : e ∈ H) (a) :
    ‖S.res B (P.base e) (site e a)‖ ∈ Set.Icc (1:ℝ) 20 := by
  have t : S.res B (P.base e) (site e a) = P.r0 e • B.chart (P.N e a) := by
    rw [S.res_eq,← map_smul]
    exact congrArg B.chart (residual (u.core _ v).mem (site e a)).symm
  have l := physical_le B (P.N e a)
  rw [u.unit v] at l
  rw [t,norm_smul,Real.norm_eq_abs,abs_of_pos (u.pos v)]
  exact ⟨one_le_mul_of_one_le_of_one_le (u.start v).1 l,
    (mul_le_mul (u.start v).2 (u.view v a) (norm_nonneg _) (by norm_num)).trans_eq (by norm_num)⟩

theorem gradient (v : e ∈ H) (a) :
    ‖S.grad B (P.base e) (site e a)-S.grad B (P.base e) (site e (!a))‖ ≤ 208 := by
  have h := u.core _ v
  have d : ‖S.Q (P.base e) (site e a)-S.Q (P.base e) (site e (!a))‖ ≤ 8*B.D := by
    rw [norm_sub_rev]
    exact (P.D_eq e a).le.trans (u.high _ v)
  exact (dual_estimate h.mem (h.inc (!a)) (u.start v).1 h.mem (h.inc a) (u.start v).1
    le_rfl d (u.vertical _ v (!a)) (u.vertical _ v a)).trans_eq (by norm_num)

theorem separation (v : e ∈ H) (a) :
    4 ≤ ‖B.P (S.grad B (P.base e) (site e a)-S.grad B (P.base e) (site e (!a)))‖ := by
  rw [S.chord_size,dist_comm,dist_eq_norm,le_div_iff₀ B.pos]
  exact (u.low _ v).trans_eq (P.D_eq e a).symm

theorem angle (v : e ∈ H) (a) :
    2/10000 ≤ |inner ℝ
      (Frame.direction (S.grad B (P.base e) (site e a)-S.grad B (P.base e) (site e (!a))))
      (Frame.direction (S.res B (P.base e) (site e a)))| := by
  have s := u.separation v a
  have r := u.residuals v a
  have c := u.gradient v a
  have p := lt_of_lt_of_le (by norm_num : (0:ℝ) < 4) (s.trans (B.contract _))
  have l := zero_lt_one.trans_le r.1
  rw [Frame.direction,Frame.direction,real_inner_smul_left,real_inner_smul_right,
    abs_mul,abs_mul,abs_of_pos (inv_pos.mpr p),abs_of_pos (inv_pos.mpr l),
    ← div_eq_inv_mul,← div_eq_inv_mul,le_div_iff₀ p,le_div_iff₀ l,
    Sample.chord B (u.core _ v).mem ((u.core _ v).inc a) ((u.core _ v).inc (!a)),
    neg_div,abs_neg,abs_of_nonneg (by positivity)]
  linarith only [mul_le_mul c r.2 (norm_nonneg _) (by norm_num),
    pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 4) s 2]

end Narrow

end
end Voronoi.ContactOrder
