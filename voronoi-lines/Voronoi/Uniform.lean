import Voronoi.Exposure
import Voronoi.Rate.Optimize

/-!
# An upper bound with absolute constants and no free exponent
-/

namespace Voronoi

namespace Short

private noncomputable def multiplier : ℝ := 2 * (1+4/Real.log 2)^3

private theorem uniform {j : ℕ} (p : 0 < j) (b : ℕ) :
    pricePower b 2 (1/(j:ℝ)) ≤ multiplier*b := by
  have t := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have x : (1:ℝ) ≤ j := by exact_mod_cast p
  have v : (1:ℝ) ≤ 1 + 4/Real.log 2 := le_add_of_nonneg_right (by positivity)
  have d : 1/(j:ℝ) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by simpa using x)
  have y : ((2:ℕ):ℝ) + 1/j ≤ ((3:ℕ):ℝ) := by push_cast; linarith
  have z := Real.rpow_le_rpow_of_exponent_le v y
  rw [Real.rpow_natCast] at z
  exact (mul_le_mul_of_nonneg_left z (by positivity : 0 ≤ 2*(b:ℝ))).trans_eq
    (by unfold multiplier; ring)

end Short

/-- Count features, nearest-line memberships and ordered closure incidences
for every nonempty family of distinct lines. The factor after the two
logarithms is the exponential of a fixed sublinear power of the double log. -/
theorem line_voronoi_uniform :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ c < 1 ∧
    ∀ L : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))), L.Nonempty →
    (∀ i ∈ L, Module.finrank ℝ i.direction = 1) →
    (lineDiagram L).Finite ∧ (lineMemberships L).Finite ∧ (lineIncidences L).Finite ∧
      ((lineDiagram L).ncard : ℝ) + (lineMemberships L).ncard + (lineIncidences L).ncard ≤
        (L.card:ℝ)^2 * (1 + Real.log (L.card:ℝ))^2 *
          Real.exp (C * (1 + Real.log (1 + Real.log (L.card:ℝ)))^(1-c)) := by
  obtain ⟨B,h,w⟩ := Exposure.family Short.budget (Exposure.tested_budget Germ.limit)
  obtain ⟨C,c,P,Q,R,a⟩ := Rate.balance ((Rate.Magn.const Short.multiplier).mul h.real)
    1 zero_le_one
  refine ⟨C,c,P,Q,R,?_⟩
  intro L ne dim
  let x := 1 + Real.log (L.card:ℝ)
  have pn : (1:ℝ) ≤ L.card := by exact_mod_cast Finset.card_pos.mpr ne
  have px : 1 ≤ x := le_add_of_nonneg_right (Real.log_nonneg pn)
  have x0 : 0 < x := zero_lt_one.trans_le px
  obtain ⟨j,pj,t⟩ := a x px
  have p : 0 < (j:ℝ) := by exact_mod_cast pj
  obtain ⟨fd,fm,fi,g⟩ :=
    (w j pj).2 (1/j) (by positivity) (div_mul_cancel₀ _ p.ne').ge L ne dim
  refine ⟨fd,fm,fi,g.trans ?_⟩
  rw [Real.rpow_add x0,Real.rpow_natCast]
  have s := (mul_le_mul_of_nonneg_right (Short.uniform pj (B j))
    (Real.rpow_nonneg x0.le _)).trans t
  exact le_trans (le_of_eq (by ring :
    Short.pricePower (B j) 2 (1/(j:ℝ)) * (L.card:ℝ)^2 * (x^2*x^(1/(j:ℝ))) =
      (L.card:ℝ)^2*x^2*(Short.pricePower (B j) 2 (1/(j:ℝ))*x^(1/(j:ℝ)))))
    (mul_le_mul_of_nonneg_left s (by positivity))

end Voronoi
