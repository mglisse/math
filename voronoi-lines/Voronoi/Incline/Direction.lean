import Voronoi.Incline.Frame

/-!
# Two observations bound the spread and the difference in tilts
-/

namespace Voronoi.Incline

open Finset Exponent Departure
open scoped Classical
noncomputable section

variable {ι : Type} {a b c d i j k : ι} {V : Finset ι} {E : Finset (ι × ι)}
variable {f g : Frame R3} {L S : ι → Site R3} {Z : ι → R3} {h : Site R3}
variable {n m q l : ℕ} {l₀ z₀ : Fin n → ℝ} {e : Fin m ↪o Fin n}
variable {s t x y r w A H K B D U R M ε δ θ η ρ σ α β τ γ : ℝ}
variable {X Y O Q N T W p u v z : R3}

theorem transverse_component (unit : ‖u‖ = 1) (perp : inner ℝ f.e u = 0)
    (size : ‖u-f.N‖ ≤ 1/5)
    (first : |inner ℝ v f.N| ≤ B) (last : |inner ℝ v u| ≤ B) :
    ‖u-f.N‖ * |inner ℝ v f.T| ≤ 4*B := by
  have x := horizontal unit size
  rw [real_inner_comm f.e u,perp,abs_zero,add_zero] at x
  have a := split_inner f v u
  rw [real_inner_comm u f.e] at perp
  rw [perp,zero_mul,add_zero,← sub_eq_iff_eq_add'] at a
  have b := abs_real_inner_le_norm u f.N
  rw [unit,f.normN,one_mul] at b
  have z := mul_le_of_le_one_left (abs_nonneg (inner ℝ v f.N)) b
  have c := abs_sub (inner ℝ v u) (inner ℝ u f.N * inner ℝ v f.N)
  rw [a,abs_mul,abs_mul] at c
  linarith only [c,z,first,last,mul_le_mul_of_nonneg_right x (abs_nonneg (inner ℝ v f.T))]

/-- At the distant observation the two normals on the first line
give a well conditioned basis after multiplying by U. -/
theorem spread (unit : ‖u‖ = 1) (perp : inner ℝ f.e u = 0)
    (front : 0 ≤ inner ℝ v f.e) (norm : ‖v‖ = 1)
    (first : |inner ℝ v f.N| ≤ B) (last : |inner ℝ v u| ≤ B)
    (pos : 0 < U) (near : ‖f.N-N‖ ≤ U/100)
    (far : U ≤ ‖u-N‖) (small : ‖u-N‖ ≤ 1/10) :
    U * ‖v-f.e‖ ≤ 20*B ∧ |inner ℝ (v-f.e) N| ≤ 2*B := by
  have a := norm_sub_le_norm_sub_add_norm_sub u N f.N
  rw [norm_sub_rev N f.N] at a
  have z := norm_sub_le_norm_sub_add_norm_sub u f.N N
  have low : U ≤ 2*‖u-f.N‖ := by linarith only [near,z,far,pos]
  have high : ‖u-f.N‖ ≤ 1/5 := by linarith only [a,near,far,small]
  have x := transverse_component unit perp high first last
  have b := near_axis norm front
  have d : U * ‖v-f.e‖ ≤ 20*B := by
    linarith only [x,mul_le_mul_of_nonneg_right low (abs_nonneg (inner ℝ v f.T)),
      mul_le_mul_of_nonneg_left b pos.le,first,abs_nonneg (inner ℝ v f.N),
      mul_le_of_le_one_left (abs_nonneg (inner ℝ v f.N))
        (by linarith only [far,small] : U ≤ 1)]
  refine ⟨d,?_⟩
  have sc := abs_real_inner_le_norm (v-f.e) (N-f.N)
  rw [inner_sub_right,inner_sub_left v f.e f.N,f.eN,sub_zero,norm_sub_rev N f.N] at sc
  have y := abs_add_le (inner ℝ (v-f.e) N-inner ℝ v f.N) (inner ℝ v f.N)
  rw [sub_add_cancel] at y
  linarith only [sc,y,d,first,abs_nonneg (inner ℝ v f.N),
    mul_le_mul_of_nonneg_left near (norm_nonneg (v-f.e))]

end
end Voronoi.Incline
