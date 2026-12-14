import Voronoi.AngularScale.Large

/-!
# Two coefficients control an angular comparison
-/

namespace Voronoi.AngularScale

open Finset Exponent Exponent.Count Exponent.Nearest Angular AngularCount
open scoped Classical
noncomputable section

variable {E α : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {m n q B : ℕ} {a b c d i j h l y z : α} {F G : α → α → Prop}
variable {V : Finset α} {left : α → Prop} {L : α → Site E} {f : Frame E}
variable {ε K θ r x t : ℝ} {H X w : α → α → ℝ} {T : Fin m → ℝ}

/-- Central direction and offset comparisons, with the larger index last. -/
def D (f : Frame E) (L : α → Site E) (t : ℝ) (i j : α) :=
  inner ℝ ((L j).u-(L i).u) (f.V t 0)
def P (f : Frame E) (L : α → Site E) (t : ℝ) (i j : α) :=
  inner ℝ ((L j).p-(L i).p) (f.V t 0)

def factor (b : Bool) (t : ℝ) := if b then t else 1
def coeff (b : Bool) (f : Frame E) (v : E) :=
  if b then |inner ℝ v f.T| else |inner ℝ v f.N|
def peak (f : Frame E) (v : E) (t : ℝ) := max |inner ℝ v f.N| (t*|inner ℝ v f.T|)

variable {v : E}

theorem factor_pos (b : Bool) (pt : 0 < t) : 0 < factor b t := by
  cases b <;> simp [factor,pt]

theorem greatest (f : Frame E) (v : E) (t : ℝ) :
    ∃ b, peak f v t = coeff b f v*factor b t := by
  unfold peak
  rcases le_total |inner ℝ v f.N| (t*|inner ℝ v f.T|) with h|h
  · exact ⟨true,(max_eq_right h).trans (mul_comm ..)⟩
  · exact ⟨false,(max_eq_left h).trans (mul_one _).symm⟩

theorem center_bound (f : Frame E) (v : E) (pt : 0 < t) :
    |inner ℝ v (f.V t 0)| ≤ 2*peak f v t := by
  rw [Frame.dotV,zero_mul,add_zero]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_of_pos pt,two_mul]
  exact add_le_add (le_max_left ..) (le_max_right ..)

theorem peak_bound (pt : 0 < t) (u : f.Stable v t) :
    peak f v t ≤ 2*|inner ℝ v (f.V t 0)| := by
  rw [Frame.dotV,zero_mul,add_zero]
  refine le_trans ?_ u
  exact max_le (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_left (abs_nonneg _))

theorem dir_peak (a : Small f (L i) ε t) (b : Small f (L j) ε t) (pt : 0 < t) :
    peak f ((L j).u-(L i).u) t ≤ 2*ε*t := by
  unfold peak
  rw [inner_sub_left,inner_sub_left]
  apply max_le
  · exact (abs_sub ..).trans ((add_le_add b.tilt a.tilt).trans_eq (by ring))
  · exact (mul_le_mul_of_nonneg_left ((abs_sub ..).trans (add_le_add b.horizontal
      a.horizontal)) pt.le).trans_eq (by ring)

theorem low_off (a : Small f (L i) ε t) :
    |inner ℝ (L i).p f.e| ≤ ε*‖(L i).p‖ := by
  have v := (abs_real_inner_le_norm (L i).p ((L i).u-f.e)).trans
    (mul_le_mul_of_nonneg_left a.near (norm_nonneg _))
  rwa [inner_sub_right,(L i).orth,zero_sub,abs_neg,mul_comm] at v

/-- When one offset dominates, the difference is almost perpendicular
to e. This lower estimate uses both horizontal components and does not
require avoiding a transition. -/
theorem off_span (g : Scale ε K)
    (a : Small f (L i) ε t) (b : Small f (L j) ε t) (pt : 0 < t) (size : t ≤ 1)
    (far : 2*‖(L i).p‖ < ‖(L j).p‖) :
    t*‖(L j).p‖ ≤ 4*(|inner ℝ ((L j).p-(L i).p) f.N|+
      t*|inner ℝ ((L j).p-(L i).p) f.T|) := by
  let v := (L j).p-(L i).p
  have u : |inner ℝ v f.e| ≤ 2*η*‖(L j).p‖ := by
    unfold v
    rw [inner_sub_left]
    refine (abs_sub ..).trans ?_
    have le : ‖(L i).p‖ ≤ ‖(L j).p‖ := by linarith only [far,norm_nonneg (L i).p]
    linarith only [low_off a,low_off b,mul_le_mul_of_nonneg_left le g.pos.le,
      mul_le_mul_of_nonneg_right g.tiny (norm_nonneg (L j).p)]
  have l := norm_sub_norm_le (L j).p (L i).p
  have c := mul_le_mul_of_nonneg_left (l.trans (f.norm_bound v)) pt.le
  have d := mul_le_mul_of_nonneg_right size (abs_nonneg (inner ℝ v f.N))
  have e := mul_le_mul_of_nonneg_left u pt.le
  simp only [v,η] at c d e
  linarith only [c,d,e,mul_lt_mul_of_pos_left far pt,mul_nonneg pt.le (norm_nonneg (L j).p)]

end
end Voronoi.AngularScale
