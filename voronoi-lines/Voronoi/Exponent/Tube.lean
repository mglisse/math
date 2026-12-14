import Voronoi.Exponent.Leading

/-!
# Comparison estimates in a tube

This includes the version with bounded normal displacement needed in
§8.4. A single formula handles the usual small normal displacement
in §5.2 as well. The reference direction and normal need not be
orthogonal.
-/

namespace Voronoi.Exponent.Local

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {G : Quad E} {N T L Z : E} {K ξ t c η : ℝ}

/-- The error is small except for an allowed bounded multiple of the
reference normal. Actual query displacement is t times Z. -/
def Tube (N T : E) (K η : ℝ) (Z : E) : Prop :=
  ∃ (b : ℝ) (z : E), |b| ≤ K ∧ ‖z‖ ≤ η ∧ Z = T + b • N + z

noncomputable def gradErr (K ξ η : ℝ) := cost K*((1+K)*ξ+η)
noncomputable def dotErr (K ξ η : ℝ) := K*cost K*ξ + η
noncomputable def valErr (K ξ η : ℝ) :=
  2*cost K*ξ + (K+2)*(cost K*ξ + gradErr K ξ η) + 2*dotErr K ξ η

theorem Tube.ne (h : Tube N T K η Z) : 0 ≤ η := by
  obtain ⟨_,z,_,e,_⟩ := h
  exact (norm_nonneg z).trans e

theorem Tube.size (h : Tube N T K η Z) (small : η ≤ 1) (uN : ‖N‖ = 1)
    (uT : ‖T‖ = 1) : ‖Z‖ ≤ K+2 := by
  obtain ⟨b,z,hb,hz,rfl⟩ := h
  have q := norm_add_le T (b • N)
  rw [uT,norm_smul,Real.norm_eq_abs,uN,mul_one] at q
  linarith only [q,norm_add_le (T+b • N) z,small,hz,hb]

namespace Leading

variable (h : Leading G N T K ξ t L c)
include h

theorem cost_pos : 0 < cost K := zero_lt_one.trans_le (cost_bounds h.pk).1

theorem estimate (tube : Tube N T K η Z) :
    ‖G.grad (t • Z) - L‖ ≤ gradErr K ξ η * ‖L‖ := by
  obtain ⟨b,z,hb,hz,rfl⟩ := tube
  have eq : G.grad (t • (T + b • N + z)) - L =
      (G.grad (t • T) - L) + b • t • G.H N + t • G.H z := by
    simp only [Quad.grad,Quad.H,smul_add,hess_add,hess_smul]
    module
  rw [eq]
  refine (norm_add_le _ _).trans ((add_le_add_left (norm_add_le _ _) _).trans ?_)
  rw [norm_smul,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos h.pt]
  have first := mul_le_mul hb h.tilt (mul_nonneg h.pt.le (norm_nonneg _))
    (zero_le_one.trans h.pk)
  have last := (h.bound z).trans (mul_le_mul_of_nonneg_left hz (mul_pos h.cost_pos h.pos).le)
  unfold gradErr
  linarith only [h.center,first,last]

theorem dot (tube : Tube N T K η Z) :
    |inner ℝ L Z - inner ℝ L T| ≤ dotErr K ξ η * ‖L‖ := by
  obtain ⟨b,z,hb,hz,rfl⟩ := tube
  rw [inner_add_right,inner_add_right,real_inner_smul_right,
    show ∀ a b c : ℝ, a+b+c-a=b+c by intros; ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  have first := mul_le_mul hb h.normal (abs_nonneg _) (zero_le_one.trans h.pk)
  have last := (abs_real_inner_le_norm L z).trans (mul_le_mul_of_nonneg_left hz h.pos.le)
  unfold dotErr
  linarith only [first,last]

theorem value (tube : Tube N T K η Z) (small : η ≤ 1) :
    |2*G.value (t • Z) - (1+c)*t*inner ℝ L T| ≤ valErr K ξ η * t * ‖L‖ := by
  have u := tube.size small h.unitN h.unitT
  have d := h.dot tube
  let A := G.g - c • L
  let B := G.grad (t • Z) - L
  have a : |inner ℝ A Z| ≤ cost K*ξ*‖L‖*(K+2) :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul h.start u (norm_nonneg _)
      ((norm_nonneg _).trans h.start))
  have b : |inner ℝ B Z| ≤ gradErr K ξ η * ‖L‖*(K+2) :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul (h.estimate tube) u (norm_nonneg _)
      ((norm_nonneg _).trans (h.estimate tube)))
  have eq : 2*G.value (t • Z) - (1+c)*t*inner ℝ L T =
      2*G.c + t*inner ℝ A Z + t*inner ℝ B Z +
        ((1+c)*t)*(inner ℝ L Z - inner ℝ L T) := by
    rw [G.midpoint]
    unfold A B
    simp only [real_inner_smul_right,inner_add_left,inner_sub_left,real_inner_smul_left]
    ring
  have scaled := mul_le_mul (add_le_add_right h.ct (1:ℝ)) d (abs_nonneg _)
    (by norm_num)
  rw [eq]
  refine (abs_add_le _ _).trans ((add_le_add_left (abs_add_le _ _) _).trans
    ((add_le_add_left (add_le_add_left (abs_add_le _ _) _) _).trans ?_))
  have pc := add_pos_of_pos_of_nonneg zero_lt_one h.cn
  rw [abs_mul,abs_mul,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),
    abs_of_pos h.pt,abs_of_pos (mul_pos pc h.pt)]
  unfold valErr
  linarith only [h.base,mul_le_mul_of_nonneg_left scaled h.pt.le,
    mul_le_mul_of_nonneg_left a h.pt.le,mul_le_mul_of_nonneg_left b h.pt.le]

end Leading

end Voronoi.Exponent.Local
