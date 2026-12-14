import Explicit.Bounds
import FreeLines.Roots
import Mathlib.Topology.MetricSpace.Contracting

/-!
# A quantitative implicit function lemma for the four normalized equations
-/

open Function
open scoped NNReal
noncomputable section
namespace FreeLines.Explicit

@[simp] theorem abs_sign (e : Bool) : |sign e| = 1 := by cases e <;> norm_num [sign]

private def Small (f : Scalar) : Prop :=
  (∀ x ∈ cube, |f x| ≤ 1/5) ∧
  ∀ x ∈ cube, ∀ y ∈ cube, |f x - f y| ≤ (1/2) * dist x y

private theorem linear_small {f : Scalar} (h : Bound (1/10) f) :
    Small (fun z => -f z) := by
  constructor
  · intro x hx
    exact (h.neg.value hx).trans (by norm_num)
  · intro x hx y hy
    exact (h.neg.lip hx hy).trans (mul_le_mul_of_nonneg_right (by norm_num) dist_nonneg)

private theorem square_small {f g : Scalar} (e : Bool) (h : Bound (1/10) f)
    (hg : ∀ x ∈ cube, |g x| ≤ 1/4) (hl : ∀ x y, |g x-g y| ≤ dist x y) :
    Small (fun z => -(sign e / 2 * (g z ^ 2 + f z))) := by
  constructor
  · intro x hx
    rw [abs_neg, abs_mul, abs_div, abs_sign, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    have hg' := pow_le_pow_left₀ (abs_nonneg _) (hg x hx) 2
    rw [← abs_pow] at hg'
    linarith only [hg', h.value hx, abs_add_le (g x ^ 2) (f x)]
  · intro x hx y hy
    rw [neg_sub_neg,abs_sub_comm,← mul_sub,abs_mul,abs_div,abs_sign,
      abs_of_pos (by norm_num : (0:ℝ) < 2), add_sub_add_comm, sq_sub_sq]
    have s := (abs_add_le ..).trans (add_le_add (hg x hx) (hg y hy))
    have p := mul_le_mul s (hl x y) (abs_nonneg _) (by norm_num)
    have a := abs_add_le ((g x+g y)*(g x-g y)) (f x-f y)
    rw [abs_mul] at a
    linarith only [h.lip hx hy,p,a,dist_nonneg (x := x) (y := y)]

private theorem solve_step (F : Chart → Chart) (hd : Differentiable ℝ F)
    (s1 : Small (fun z => (z - F z).1))
    (s2 : Small (fun z => (z - F z).2.1))
    (s3 : Small (fun z => (z - F z).2.2.1))
    (s4 : Small (fun z => (z - F z).2.2.2)) :
    ∃ z ∈ cube, F z = 0 ∧ Regular F z := by
  let T (z : Chart) := z - F z
  have inside (x : Chart) (hx : x ∈ cube) : T x ∈ Metric.ball (0 : Chart) (1/4) := by
    have le : ‖T x‖ ≤ 1/5 := by
      simp only [norm_prod_le_iff, Real.norm_eq_abs]
      exact ⟨s1.1 x hx,s2.1 x hx,s3.1 x hx,s4.1 x hx⟩
    rw [Metric.mem_ball,dist_zero_right]
    exact lt_of_le_of_lt le (by norm_num)
  let K : ℝ≥0 := 1/2
  have lip (x : Chart) (hx : x ∈ cube) (y : Chart) (hy : y ∈ cube) :
      dist (T x) (T y) ≤ (K : ℝ) * dist x y := by
    simp only [Prod.dist_eq, max_le_iff, Real.dist_eq, K, NNReal.coe_div, NNReal.coe_one,
      NNReal.coe_ofNat]
    exact ⟨s1.2 x hx y hy,s2.2 x hx y hy,s3.2 x hx y hy,s4.2 x hx y hy⟩
  have maps : Set.MapsTo T cube cube :=
    fun x hx => Metric.ball_subset_closedBall (inside x hx)
  have hc : ContractingWith K (maps.restrict T cube cube) :=
    ⟨by norm_num [K], LipschitzWith.of_dist_le_mul fun x y => lip x x.2 y y.2⟩
  have h0 : (0:Chart) ∈ cube := Metric.mem_closedBall_self (by norm_num)
  obtain ⟨z,hz,hf,_⟩ := ContractingWith.exists_fixedPoint' Metric.isClosed_closedBall.isComplete
    maps hc h0 (edist_ne_top 0 (T 0))
  have eq : T z = z := hf
  have ne := Metric.closedBall_mem_nhds_of_mem (eq ▸ inside z hz :
    z ∈ Metric.ball (0 : Chart) (1/4))
  refine ⟨z,hz,sub_eq_self.mp eq,?_⟩
  have le : ‖fderiv ℝ T z‖ ≤ (1:ℝ)/2 := by
    simpa [K] using norm_fderiv_le_of_lipschitzOn ℝ ne
      (LipschitzOnWith.of_dist_le_mul (K := K) lip)
  unfold Regular
  rw [injective_iff_map_eq_zero]
  intro y hy
  have h := ContinuousLinearMap.le_of_opNorm_le _ le y
  have d : fderiv ℝ T z = ContinuousLinearMap.id ℝ Chart - fderiv ℝ F z := by
    rw [show T = id - F from rfl, fderiv_sub (differentiableAt_id) (hd z), fderiv_id]
  rw [d, ContinuousLinearMap.sub_apply, hy, sub_zero, ContinuousLinearMap.id_apply] at h
  exact norm_le_zero_iff.mp (by linarith)

theorem solve (e f : Bool) (F : Chart → Chart) (hd : Differentiable ℝ F)
    {r₁ r₂ r₃ r₄ : Scalar} (h₁ : Bound (1/10) r₁) (h₂ : Bound (1/10) r₂)
    (h₃ : Bound (1/10) r₃) (h₄ : Bound (1/10) r₄)
    (eq : ∀ z, F z = (z.1+r₁ z, z.2.1+r₂ z,
      z.2.2.1 + sign e/2 * (z.2.2.1^2+r₃ z), z.2.2.2 + sign f/2 * (z.2.2.2^2+r₄ z))) :
    ∃ z ∈ cube, F z = 0 ∧ Regular F z := by
  apply solve_step _ hd <;> simp only [eq, Prod.fst_sub, Prod.snd_sub, sub_add_cancel_left]
  · exact linear_small h₁
  · exact linear_small h₂
  · exact square_small e h₃ (fun _ hz => (coords hz).2.2.1) (fun x y => (dist_coords x y).2.2.1)
  · exact square_small f h₄ (fun _ hz => (coords hz).2.2.2) (fun x y => (dist_coords x y).2.2.2)

end FreeLines.Explicit
