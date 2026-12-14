import Voronoi.AngularScale.Stations

/-!
# Factoring the score difference, with a uniform remainder
-/

namespace Voronoi.AngularScale

open Finset Exponent Exponent.Count Exponent.Nearest Angular AngularCount
open scoped Classical
noncomputable section

variable {E α : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {m n q B : ℕ} {a b c d i j h l y z : α} {F G : α → α → Prop}
variable {V : Finset α} {left : α → Prop} {L : α → Site E} {f : Frame E}
variable {ε K θ r x t : ℝ} {H X w : α → α → ℝ} {T : Fin m → ℝ}
variable {o W : ℝ} {ω : Fin m → ℝ}

variable {p : ℝ}

theorem quadratic (pr : 0 < r)
    (mi : ‖(L i).p‖ ≤ p) (mj : ‖(L j).p‖ ≤ p) (low : p ≤ ε*r*θ) :
    |(‖(L j).p‖^2-‖(L i).p‖^2)/(2*r)| ≤ ε*θ*p := by
  have pm := (norm_nonneg _).trans mi
  rw [abs_div,abs_of_pos (by positivity : 0 < 2*r),div_le_iff₀ (by positivity)]
  have l := mul_le_mul_of_nonneg_right low pm
  have u := pow_le_pow_left₀ (norm_nonneg _) mi 2
  have v := pow_le_pow_left₀ (norm_nonneg _) mj 2
  exact (abs_sub ..).trans (by
    rw [abs_of_nonneg (sq_nonneg _),abs_of_nonneg (sq_nonneg _)]
    linarith only [l,u,v])

theorem horizontal (f : Frame E) (hx : |x| ≤ ε*θ)
    (mi : ‖(L i).p‖ ≤ p) (mj : ‖(L j).p‖ ≤ p) :
    |x*inner ℝ ((L j).p-(L i).p) f.e| ≤ 2*ε*θ*p := by
  have h := abs_real_inner_le_norm ((L j).p-(L i).p) f.e
  rw [f.norme,mul_one] at h
  have a := (h.trans (norm_sub_le ..)).trans (add_le_add mj mi)
  rw [abs_mul]
  exact (mul_le_mul hx a (abs_nonneg _) ((abs_nonneg _).trans hx)).trans_eq (by ring)

/-- Compare the score difference divided by the height to the sum
of the central offset term and the station term. -/
theorem error (f : Frame E) (pr : 0 < r) (hx : |x| ≤ ε*θ)
    (mi : ‖(L i).p‖ ≤ p) (mj : ‖(L j).p‖ ≤ p) (low : p ≤ ε*r*θ) :
    |(slice f (L j) r θ x - slice f (L i) r θ x)/r -
      (P f L θ i j + slope f L θ x i j * avg f L θ r x i j)| ≤ 3*ε*θ*p := by
  unfold slice
  rw [gap_identity (L j) (L i) _ pr]
  have e : inner ℝ ((L j).p-(L i).p) (f.V θ x) =
      P f L θ i j + x*inner ℝ ((L j).p-(L i).p) f.e := by
    simp only [P,Frame.dotV,zero_mul,add_zero]
  rw [e]
  have u := (abs_sub ..).trans
    (add_le_add (horizontal f hx mi mj) (quadratic pr mi mj low))
  convert u using 1
  · congr 1
    unfold slope avg
    ring
  · ring

theorem Moment.tied (s : Moment F f L ε K θ H X w o) (e : F c b) :
    |P f L θ c b + slope f L θ (X c b) c b * avg f L θ (H c b) (X c b) c b| ≤
      |P f L θ c b|/2 := by
  have v := s.center e
  have a := error f v.pos v.width (s.heights e) le_rfl v.off₂
  rw [v.tie,sub_self,zero_div,zero_sub,abs_neg] at a
  have z := s.spread e
  have h : ε ≤ 1/1000 := s.basic.tiny.trans (by norm_num [η])
  linarith only [a,z,abs_nonneg (P f L θ c b),
    mul_le_mul_of_nonneg_right h (mul_nonneg s.pos.le (norm_nonneg (L b).p))]

end
end Voronoi.AngularScale
