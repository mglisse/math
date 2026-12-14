import Voronoi.Fan.Basic

/-!
# All the other scores change in the same direction on a bisector slice
-/

namespace Voronoi.Fan

open Finset Exponent Exponent.Nearest Arbitrary Set Filter
open scoped Classical Topology
noncomputable section

variable {α : Type} {L B : α → Site R3} {S T U V : Finset α}
variable {i j k l : α} {x y z p v w e : R3} {t r s : ℝ} {a b d m n G : ℕ}

def grad (L : α → Site R3) (i j : α) (x : R3) := (L i).foot x - (L j).foot x

def gap (L : α → Site R3) (i j : α) (x : R3) := (L i).score x - (L j).score x

theorem secant (L : α → Site R3) (i j : α) (y z : R3) :
    inner ℝ (grad L i j ((2:ℝ)⁻¹ • (y+z))) (y-z) = gap L i j y - gap L i j z := by
  simp only [grad,gap,Site.foot,Site.atStation,Site.score,Site.station,
    inner_sub_left,inner_sub_right,inner_add_left,inner_add_right,
    real_inner_smul_left,real_inner_smul_right]
  ring

theorem Slice.same_sign
    (sl : Slice (grad L k j x) v e)
    (hi : inner ℝ (grad L i j x) v < 0) (hl : inner ℝ (grad L l j x) v < 0) :
    ∀ᶠ p in 𝓝 x, ∀ w : R3, w ≠ 0 → inner ℝ (grad L k j p) w = 0 →
      inner ℝ e w = 0 → 0 < inner ℝ (grad L i j p) w * inner ℝ (grad L l j p) w := by
  have b : ∀ᶠ p in 𝓝 x, ∀ w ∈ Metric.sphere (0:R3) 1,
      inner ℝ (grad L k j p) w = 0 → inner ℝ e w = 0 →
      0 < inner ℝ (grad L i j p) w * inner ℝ (grad L l j p) w := by
    refine (isCompact_sphere _ _).eventually_forall_of_forall_eventually ?_
    intro w mw
    have c (a : α) : Continuous (fun q : R3 × R3 => inner ℝ (grad L a j q.1) q.2) := by
      unfold grad Site.foot Site.atStation Site.station
      fun_prop
    by_cases t : inner ℝ (grad L k j x) w = 0
    · by_cases s : inner ℝ e w = 0
      · have d : 0 < inner ℝ (grad L i j x) w * inner ℝ (grad L l j x) w := by
          obtain ⟨r,rfl⟩ := sl.line w t s
          have nr : r ≠ 0 := by
            rintro rfl
            simp at mw
          rw [real_inner_smul_right,real_inner_smul_right,mul_mul_mul_comm]
          exact mul_pos (mul_self_pos.mpr nr) (mul_pos_of_neg_of_neg hi hl)
        exact (((c i).mul (c l)).continuousAt (x:=(x,w)) |>.eventually_const_lt d).mono
          fun _ g _ _ => g
      · have ce : Continuous (fun q : R3 × R3 => inner ℝ e q.2) := by fun_prop
        exact ((ce.continuousAt (x:=(x,w))).eventually_ne s).mono fun _ g _ h => (g h).elim
    · exact (((c k).continuousAt (x:=(x,w))).eventually_ne t).mono fun _ g h => (g h).elim
  filter_upwards [b] with p g w nw t s
  have h := g (‖w‖⁻¹ • w) (by simp [norm_smul,norm_ne_zero_iff.mpr nw])
    (by rw [real_inner_smul_right,t,mul_zero]) (by rw [real_inner_smul_right,s,mul_zero])
  rw [real_inner_smul_right,real_inner_smul_right,mul_mul_mul_comm] at h
  exact pos_of_mul_pos_right h (mul_self_nonneg _)

/-- The assertion holds in one neighborhood for both endpoints. -/
theorem Slice.compare
    (sl : Slice (grad L k j x) v e)
    (hi : inner ℝ (grad L i j x) v < 0) (hl : inner ℝ (grad L l j x) v < 0) :
    ∀ᶠ p : R3 × R3 in 𝓝 (x,x), p.1 ≠ p.2 → gap L k j p.1 = gap L k j p.2 →
      inner ℝ e (p.1-x) = inner ℝ e (p.2-x) →
      0 < (gap L i j p.1 - gap L i j p.2) * (gap L l j p.1 - gap L l j p.2) := by
  have c : Tendsto (fun z : R3 × R3 => (2:ℝ)⁻¹ • (z.1+z.2)) (𝓝 (x,x)) (𝓝 x) := by
    have b : (2:ℝ)⁻¹ • (x+x) = x := by module
    simpa only [b] using
      (show ContinuousAt (fun z : R3 × R3 => (2:ℝ)⁻¹ • (z.1+z.2)) (x,x) by fun_prop).tendsto
  filter_upwards [c.eventually (sl.same_sign hi hl)] with p g ne eq d
  rw [← secant,← secant]
  refine g _ (sub_ne_zero.mpr ne) (by rw [secant,eq,sub_self]) ?_
  rw [inner_sub_right,inner_sub_right] at d
  exact (inner_sub_right _ _ _).trans (sub_eq_zero.mpr (sub_left_inj.mp d))

end
end Voronoi.Fan
