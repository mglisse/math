import Voronoi.Arbitrary.Subfamily

/-!
# Six signed displacements and a forced crossing
-/

namespace Voronoi.Arbitrary

open Exponent Exponent.Nearest Set Filter Finset
open scoped Classical Topology

variable {α : Type} {L B : α → Site R3} {S T U V : Finset α}
variable {i j k l : α} {x y z p v : R3} {t r s : ℝ} {a b d m n : ℕ}

noncomputable def drive : Fin 7 → R3 :=
  ![0,axis 0,axis 1,axis 2,-axis 0,-axis 1,-axis 2]

@[simp] theorem drive_zero : drive 0 = 0 := rfl

theorem drive_pos (h : x ≠ 0) (p : r ≠ 0) :
    ∃ c : Fin 7, c ≠ 0 ∧ 0 < inner ℝ x (drive c) * r := by
  obtain ⟨k,d⟩ := some_axis h
  rcases lt_or_gt_of_ne (mul_ne_zero d p) with g|g
  · have f : 0 < inner ℝ x (-axis k) * r := by rwa [inner_neg_right,neg_mul,neg_pos]
    fin_cases k
    · exact ⟨4,by decide,f⟩
    · exact ⟨5,by decide,f⟩
    · exact ⟨6,by decide,f⟩
  · fin_cases k
    · exact ⟨1,by decide,g⟩
    · exact ⟨2,by decide,g⟩
    · exact ⟨3,by decide,g⟩

noncomputable def diff (L : α → Site R3) (i j : α) (x : R3) :=
  (L i).sqDist x - (L j).sqDist x

theorem diff_cont (i j : α) : Continuous (fun z : (α → Site R3) × R3 => diff z.1 i j z.2) := by
  simp only [diff,Site.sqDist,Site.distance]
  exact (continuous_snd.norm.pow 2 |>.sub (continuous_const.mul (score_joint i))).sub
    ((continuous_snd.norm.pow 2).sub (continuous_const.mul (score_joint j)))

theorem diff_insert (h : x ∈ ties L U) (m : j ∈ U) (e : diff L i j x = 0) :
    x ∈ ties L (insert i U) := by
  apply tied_sq_iff.mpr
  have g (a) (ha : a ∈ insert i U) : (L a).sqDist x = (L j).sqDist x := by
    rcases mem_insert.mp ha with rfl|b
    · exact sub_eq_zero.mp e
    · exact tied_sq_iff.mp h _ b _ m
  exact fun a ha b hb => (g a ha).trans (g b hb).symm

variable {w : α → R3}

@[simp] theorem travel_zero (L : α → Site R3) (w : α → R3) : travel L w 0 = L := by
  funext i
  simp [travel,translate]

theorem travel_fixed (L : α → Site R3) (m : w i = 0) (t : ℝ) :
    travel L w t i = L i := by simp [travel,translate,m]

theorem travel_near (L : α → Site R3) (w : α → R3) :
    Tendsto (travel L w) (𝓝[>] 0) (𝓝 L) := by
  have c : Continuous (travel L w) :=
    (translate_cont L).comp (continuous_pi fun i => continuous_id.smul continuous_const)
  simpa only [travel_zero] using
    (c.continuousAt (x:=0)).continuousWithinAt (s:=Set.Ioi 0) |>.tendsto

theorem force_product {f : (α → Site R3) → ℝ}
    (c : ContinuousAt f L) (e : diff L i j x = 0) (m : w j = 0)
    (p : 0 < inner ℝ ((L i).residual x) (w i) * f L) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), diff (travel L w t) i j x * f (travel L w t) < 0 := by
  have g : HasDerivAt (fun t : ℝ => x - t • w i) (-w i) 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const (w i)).const_sub x
  have h : HasDerivAt (fun t => diff (travel L w t) i j x)
      (-(2 * inner ℝ ((L i).residual x) (w i))) 0 := by
    simp only [diff,travel_fixed L m,travel_sq]
    simpa only [zero_smul,sub_zero,inner_neg_right,mul_neg] using
      ((L i).sqDist_deriv g).sub_const ((L j).sqDist x)
  have l := h.tendsto_slope_zero_right.mul (c.tendsto.comp (travel_near L w))
  simp only [zero_add,travel_zero,e,sub_zero,smul_eq_mul,Function.comp_apply] at l
  have a := l.eventually_lt_const (show -(2 * inner ℝ ((L i).residual x) (w i)) * f L < 0 by
    linarith only [p])
  filter_upwards [a,self_mem_nhdsWithin] with t b pt
  rw [mul_assoc,inv_mul_lt_iff₀ (show 0 < t from pt),mul_zero] at b
  exact b

theorem product_zero {f : ℝ → ℝ} (a : (0:ℝ) ∈ Set.Icc (-r) r) (b : t ∈ Set.Icc (-r) r)
    (c : ContinuousOn f (Set.Icc (-r) r)) (p : f 0 * f t < 0) :
    ∃ u ∈ Set.Icc (-r) r, f u = 0 := by
  rcases mul_neg_iff.mp p with h|h
  · exact isPreconnected_Icc.intermediate_value₂ b a c continuousOn_const h.2.le h.1.le
  · exact isPreconnected_Icc.intermediate_value₂ a b c continuousOn_const h.1.le h.2.le

end Voronoi.Arbitrary
