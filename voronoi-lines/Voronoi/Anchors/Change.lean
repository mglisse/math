import Voronoi.Anchors.Power

/-!
# Change of height on a unit band
-/

namespace Voronoi.Anchors

open Finset Exponent Exponent.Count Nearest Budget Orders Short Polar
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j : Finset S.label} {x y : S.label}
variable {k m b n D r q l : ℕ} {K R H c C δ M ε s η : ℝ} {N : R3}
variable {L B α θ κ : ℝ} {M' O : R3} {a : Finset S.label → ℝ}

theorem Tiny.some (e : Tiny ε S) (cut : ε ≤ c) : SomeSmall S c := by
  intro i hi
  obtain ⟨x,hx,t⟩ := e i hi
  exact ⟨x,hx,(t _ hi).trans (mul_le_mul_of_nonneg_right cut (S.positive_d i hi).le)⟩

theorem Tiny.scale (e : Tiny ε S) (p : 0 < R) : Tiny ε (S.scaled p) := by
  intro i hi
  obtain ⟨x,hx,t⟩ := e i hi
  refine ⟨x,hx,?_⟩
  intro j hj
  rw [Sample.scaled_Q,Sample.scaled_d,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (t _ hj) p.le

theorem Tiny.weak_height (e : Tiny ε S) (cut : ε ≤ 1/100)
    (u : Axis S N C) (a₀ : CloseAxis S N c) (low : c ≤ 1/100)
    (hi : i ∈ S.M) (hj : j ∈ S.M) (gap : β S N i < β S N j) :
    S.Z N i ≤ 2*S.Z N j := by
  by_contra! h
  obtain ⟨x,hx,t⟩ := e i hi
  have b : ‖S.Q i x‖ ≤ S.d j/100 := by
    linarith only [t j hj,mul_le_mul_of_nonneg_right cut (S.positive_d j hj).le]
  have z := (u.view_gain a₀ low hj hi h.le hx b).1
  have f : 0 ≤ β S N j := div_nonneg (norm_nonneg _) (u.alt hj).le
  linarith only [gap,z,f]

/-- On a single height band, the height error is measured in units
of the diameter at the center of smaller height. -/
theorem change_height (e : Tiny ε S) (cut : ε ≤ 1/100)
    (hi : i ∈ S.M) (hj : j ∈ S.M) (bi : S.Z N i ∈ Set.Icc (1:ℝ) 2)
    (bj : S.Z N j ∈ Set.Icc (1:ℝ) 2) (le : S.Z N i ≤ S.Z N j) :
    (S.Z N j-S.Z N i)*S.d i ≤ 20*(β S N i+β S N j) := by
  have pi : 0 < S.Z N i := zero_lt_one.trans_le bi.1
  have pj : 0 < S.Z N j := zero_lt_one.trans_le bj.1
  obtain ⟨x,hx,r⟩ := Sample.far hi
  obtain ⟨y,hy,t⟩ := e j hj
  have q := S.positive_d i hi
  have gap : 2*S.d i/5 ≤ ‖S.Q i x‖ - ‖S.Q j y‖ := by
    linarith only [q,r,t i hi,mul_le_mul_of_nonneg_right cut q.le]
  have h := Pressure.norm_gain _ _ _ ((half_pos q).trans_le r)
    (Pressure.height _ _ _ _ N _ _ pi pj (Sample.viewing pi) (Sample.viewing pj)
      (Sample.ball hi hx j y) (Sample.ball hj hy i x))
  have g : (S.Z N i)⁻¹-(S.Z N j)⁻¹ ≥ (S.Z N j-S.Z N i)/4 := by
    rw [inv_sub_inv pi.ne' pj.ne']
    exact div_le_div_of_nonneg_left (sub_nonneg.mpr le) (mul_pos pi pj)
      (by linarith only [mul_le_mul bi.2 bj.2 pj.le (by norm_num)])
  have h' := h.trans (norm_sub_le _ _)
  rw [Sample.view_size pi,Sample.view_size pj] at h'
  linarith only [h',mul_le_mul g gap (by positivity) ((div_nonneg (sub_nonneg.mpr le) (by norm_num)).trans g)]

end
end Voronoi.Anchors
