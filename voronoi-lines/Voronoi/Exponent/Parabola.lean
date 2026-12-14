import Voronoi.Exponent.Similarity

/-!
# Normalizing the score at a mixed edge

The estimates in (49) apply separately to every line in either
group. No division by a difference between two almost coincident
sites occurs in these estimates.
-/

namespace Voronoi.Exponent.Mixed

open Height

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {N X v w e : E} {i : Site E} {G H t L K ξ S P : ℝ}

/-- The coordinates of one actual witness. -/
structure Polar (N X v : E) (t H G : ℝ) : Prop where
  unit : ‖N‖ = 1
  dir : ‖v‖ = 1
  pt : 0 < t
  ph : 0 < H
  hor : h N X = t • v
  height : z N X = t^2/H * G

noncomputable def offset (N : E) (H P : ℝ) (i : Site E) := (z N i.p-P)/H
noncomputable def rate (N : E) (t H : ℝ) (i : Site E) := t*z N i.u/H
noncomputable def normScore (N X : E) (t P : ℝ) (i : Site E) :=
  (i.score X - z N X*P)/t^2

theorem Polar.station (p : Polar N X v t H G) (i : Site E) :
    i.station X/t = inner ℝ (h N i.u) v + G*rate N t H i := by
  rw [Site.station,dot p.unit,p.hor,p.height,real_inner_smul_right,rate]
  have pt := p.pt
  have ph := p.ph
  field_simp

theorem Polar.score (p : Polar N X v t H G) (i : Site E) (P : ℝ) :
    normScore N X t P i =
      G*offset N H P i + inner ℝ (h N i.p) v / t - (‖i.p‖/t)^2/2 +
       (i.station X/t)^2/2 := by
  rw [normScore,Site.score,dot p.unit,p.hor,p.height,real_inner_smul_right,offset]
  have pt := p.pt
  have ph := p.ph
  field_simp
  ring

theorem normScore_win (N : E) (t P : ℝ) {j : Site E} (win : i.score X ≤ j.score X) :
    normScore N X t P i ≤ normScore N X t P j :=
  div_le_div_of_nonneg_right (sub_le_sub_right win _) (sq_nonneg _)

/-- Within one role the horizontal directions use a common unit
representative e after the signs of the lines have been chosen. -/
structure Nearby (N e : E) (i : Site E) (t H ξ : ℝ) : Prop where
  axis : ‖e‖ = 1
  off : ‖i.p‖/t ≤ ξ
  tilt : |rate N t H i| ≤ ξ
  angle : ‖h N i.u-e‖ ≤ ξ

theorem Nearby.err (n : Nearby N e i t H ξ) : 0 ≤ ξ := (abs_nonneg _).trans n.tilt

theorem projection (a : ‖e‖ = 1) (b : ‖w‖ = 1) : |inner ℝ e w| ≤ 1 := by
  simpa only [a,b,one_mul] using abs_real_inner_le_norm e w

theorem Nearby.station (n : Nearby N e i t H ξ) (p : Polar N X v t H G)
    (close : ‖v-w‖ ≤ ξ) (bound : |G| ≤ K) :
    |i.station X/t - inner ℝ e w| ≤ (K+2)*ξ := by
  have a := abs_real_inner_le_norm (h N i.u-e) v
  have b := abs_real_inner_le_norm e (v-w)
  rw [inner_sub_left,p.dir,mul_one] at a
  rw [inner_sub_right,n.axis,one_mul] at b
  have g : |G*rate N t H i| ≤ K*ξ := by
    rw [abs_mul]
    exact mul_le_mul bound n.tilt (abs_nonneg _) ((abs_nonneg _).trans bound)
  rw [p.station i,abs_le]
  constructor <;> linarith only [close,n.angle,(abs_le.mp a).1,(abs_le.mp a).2,
    (abs_le.mp b).1,(abs_le.mp b).2,(abs_le.mp g).1,(abs_le.mp g).2]

theorem square_error {x y d : ℝ} (s : |y| ≤ 1) (e : |x-y| ≤ d) (tiny : d ≤ 1) :
    |x| ≤ 2 ∧ |x^2/2-y^2/2| ≤ 2*d := by
  have a : |x| ≤ 2 := by
    linarith only [e,s,tiny,abs_sub_abs_le_abs_sub x y]
  refine ⟨a,?_⟩
  have sum : |x+y| ≤ 4 := (abs_add_le _ _).trans (by linarith only [a,s])
  have b := mul_le_mul e sum (abs_nonneg _) ((abs_nonneg _).trans e)
  rw [← abs_mul,mul_comm (x-y),← sq_sub_sq] at b
  rw [abs_le] at b ⊢
  constructor <;> linarith only [b.1,b.2]

noncomputable def scoreErr (K ξ : ℝ) := (2*K+6)*ξ

theorem Nearby.score (n : Nearby N e i t H ξ) (p : Polar N X v t H G)
    (P : ℝ) (uw : ‖w‖ = 1) (close : ‖v-w‖ ≤ ξ)
    (bound : |G| ≤ K) (tiny : (K+2)*ξ ≤ 1) :
    |normScore N X t P i - (G*offset N H P i + (inner ℝ e w)^2/2)| ≤ scoreErr K ξ := by
  have b := (abs_real_inner_le_norm (h N i.p) v).trans
    (mul_le_mul_of_nonneg_right (h_bound p.unit _) (norm_nonneg _))
  rw [p.dir,mul_one] at b
  have e : |inner ℝ (h N i.p) v / t| ≤ ξ := by
    rw [abs_div,abs_of_pos p.pt]
    exact (div_le_div_of_nonneg_right b p.pt.le).trans n.off
  have kp := (abs_nonneg _).trans bound
  have l := n.err
  have le : ‖i.p‖/t ≤ 1 := by linarith only [n.off,tiny,mul_nonneg kp l,l]
  have sq : (‖i.p‖/t)^2 ≤ ξ := by
    rw [pow_two]
    exact (mul_le_of_le_one_right (div_nonneg (norm_nonneg _) p.pt.le) le).trans n.off
  have d := (square_error (projection n.axis uw) (n.station p close bound) tiny).2
  rw [p.score i P,scoreErr,abs_le]
  constructor <;> linarith only [sq,sq_nonneg (‖i.p‖/t),l,(abs_le.mp e).1,
    (abs_le.mp e).2,(abs_le.mp d).1,(abs_le.mp d).2]

end Voronoi.Exponent.Mixed
