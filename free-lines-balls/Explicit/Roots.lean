import Explicit.Errors

/-!
# An exact nonsingular root in each sign box at the prescribed scale
-/

open Function
noncomputable section
namespace FreeLines.Explicit.Box

variable (b : Box)

def normalizeOutput (z : Chart) : Chart :=
  (z.1,z.2.1 / b.M,sign b.e / 2 * (z.2.2.1/2),sign b.f / 2 * z.2.2.2)

private theorem normalizeOutput_zero (z : Chart) : b.normalizeOutput z = 0 ↔ z = 0 := by
  rcases z with ⟨_,_,_,_⟩
  simp [normalizeOutput, Prod.mk_eq_zero, div_eq_zero_iff, b.Mpos.ne']

private theorem expansion (L x r : ℝ) (z : Chart) :
    (b.normalizeOutput ∘ normalized L x r b.p b.q b.s ∘ b.center) z =
      (z.1 + b.axisError x z, z.2.1 + b.pairError x (x+L) z,
       z.2.2.1 + sign b.e/2 * (z.2.2.1^2+b.nearAverage x r z),
       z.2.2.2 + sign b.f/2 * (z.2.2.2^2+b.farError z)) := by
  simp only [comp_apply, normalizeOutput, normalized, b.axis_expansion, b.pair_expansion,
    b.near_expansion, b.far_expansion]
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ ?_)) <;> dsimp only
  · rw [show b.t z - b.p = sign b.e + z.2.2.1 by unfold t C; ring]
    unfold nearAverage
    linear_combination (sign b.e/2+z.2.2.1) * sign_sq b.e
  · unfold E
    linear_combination (sign b.f/2+z.2.2.2) * sign_sq b.f

theorem root {L x r : ℝ} (hx : |x| ≤ b.M) (hy : |x+L| ≤ b.M) (hr : |r| ≤ b.M) :
    ∃ z ∈ cube, normalized L x r b.p b.q b.s (b.center z) = 0 ∧
      Regular (normalized L x r b.p b.q b.s) (b.center z) := by
  have dc : Differentiable ℝ b.center := by unfold center u w t v C E; fun_prop
  have dn : Differentiable ℝ (normalized L x r b.p b.q b.s) :=
    ((normalized_smooth L x r b.p b.q).comp
      (show ContDiff ℝ 1 (fun z : Chart => (b.s,z)) from contDiff_const.prodMk contDiff_id)
      ).differentiable one_ne_zero
  have do' : Differentiable ℝ b.normalizeOutput := by unfold normalizeOutput; fun_prop
  obtain ⟨z,hz,h0,reg⟩ := solve b.e b.f _ (do'.comp (dn.comp dc))
    (b.axis_bound hx) (b.pair_bound hx hy) (b.near_bound hx hr) b.far_bound
    (b.expansion L x r)
  exact ⟨z,hz,(b.normalizeOutput_zero _).mp h0,reg.middle (do' _) (dn _) (dc _)⟩

private theorem abs_shift (e : Bool) {x : ℝ} (h : |x| ≤ 1/4) : |sign e + x| ≤ 5/4 :=
  (abs_add_le ..).trans (by rw [abs_sign]; linarith)

theorem shift_pos (e : Bool) {x : ℝ} (h : |x| ≤ 1/4) :
    0 < sign e * (sign e + x) := by
  have le : |sign e*x| ≤ 1/4 := by rwa [abs_mul, abs_sign, one_mul]
  rw [mul_add, ← sq, sign_sq]
  linarith only [(abs_le.mp le).1]

theorem v_pos (hq : 4 ≤ b.q) {z : Chart} (hz : z ∈ cube) : 0 < b.v z := by
  have a : |b.E z| ≤ 5/4 := abs_shift _ (coords hz).2.2.2
  unfold v
  linarith only [hq,(abs_le.mp a).1]

theorem avoid_near {z : Chart} (hz : z ∈ cube) {x P : ℝ} (hx : |x| ≤ b.M)
    (hP : |P| ≤ b.M) (gap : 4 ≤ |b.p-P|) :
    0 < leftTerm x P b.s (b.center z) := by
  let d := |b.t z - P|
  have big : 11/4 ≤ d := by
    have le : |b.C z| ≤ 5/4 := abs_shift _ (coords hz).2.2.1
    have a : |b.p-P| ≤ d + |b.C z| := by
      convert abs_sub (b.t z - P) (b.C z) using 2
      unfold t
      ring
    linarith
  have cu : |b.s*x*(b.M*z.2.1)| ≤ 1/100 := by
    have c := (b.capS.mul (Cap.unit b.one hx)).mul (b.capM.mul (Cap.coord₂ b.one))
    exact c.zero.value hz |>.trans (by norm_num)
  have cv : |b.s*x*(4*b.v z)| ≤ 8/100 := by
    have c := (b.capS.mul (Cap.unit b.one hx)).mul (b.cap4.mul b.capV)
    exact c.zero.value hz |>.trans (by norm_num)
  have sk : |b.s*x*(4*b.v z)*(b.t z-P)| ≤ 8/100*d := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right cv (abs_nonneg _)
  have cq := (b.capQuadratic hx).zero.value hz
  have cr := (b.capNearRest hx hP).zero.value hz
  have bound : 0 < 2*(d^2-1) - 1/4 - (1+8*d)/100 - 94/10000 := by
    nlinarith only [big]
  rw [b.near_expansion]
  unfold nearError
  rw [show b.s*x*(-(b.M*z.2.1) + 4*b.v z*(b.t z-P)) =
    -(b.s*x*(b.M*z.2.1)) + b.s*x*(4*b.v z)*(b.t z-P) by ring]
  rw [show (b.t z - P)^2 = d^2 from (sq_abs _).symm]
  linarith only [bound, (abs_le.mp (coords hz).1).2, (abs_le.mp cu).2,
    (abs_le.mp sk).1, (abs_le.mp cq).1, (abs_le.mp cr).1]

theorem avoid_far {z : Chart} (hz : z ∈ cube) {Q : ℝ} (gap : 4 ≤ |b.q-Q|) :
    0 < farTerm Q b.s (b.center z) := by
  have le : |b.E z| ≤ 5/4 := abs_shift _ (coords hz).2.2.2
  have st := b.capST.zero.value hz
  have a : |b.q-Q| ≤ |b.s*b.t z + b.v z-Q| + |b.s*b.t z + b.E z| := by
    convert abs_sub (b.s*b.t z + b.v z-Q) (b.s*b.t z + b.E z) using 2
    unfold v
    ring
  have l : 2 ≤ |b.s*b.t z + b.v z-Q| := by
    linarith only [le,st,gap,a,abs_add_le (b.s*b.t z) (b.E z)]
  have l2 := pow_le_pow_left₀ (by norm_num) l 2
  rw [sq_abs] at l2
  have h1 := (b.capSlope₁.sq.zero.value hz)
  have h2 := (b.capSlope₂.sq.zero.value hz)
  rw [abs_of_nonneg (sq_nonneg _)] at h1 h2
  unfold farTerm center test
  dsimp only
  linarith only [l2,h1,h2,sq_nonneg (b.s^2*b.u z+b.s*b.w z),
    sq_nonneg (b.s^2*b.v z*(b.s^2*b.u z+b.s*b.w z)-b.s^3*b.w z*(b.s*b.t z+b.v z-Q))]

end FreeLines.Explicit.Box
