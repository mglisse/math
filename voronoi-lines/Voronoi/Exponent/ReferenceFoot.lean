import Voronoi.Exponent.SideSamples

/-!
# The large reference feet and slopes in (36)
-/

namespace Voronoi.Exponent.NearFoot

open Set Finset Count Height Nearest Local
open scoped Classical

variable {χ : Option ℕ}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {S : Sample E χ} {N X Y T O : E} {i j o : Finset S.label} {x y : S.label}
variable {α θ η κ ζ δ ρ ξ d t ω τ ε K : ℝ} {q n b l D : ℕ}
variable {u : Node S N} {G : TestGraph S q} {A : Annuli n κ}
variable {s : Scale E} {f g : Frame E}

namespace Batch

variable (a : Batch G u A d ρ ζ) (p : Prepared S N α θ o)
variable (cap : θ ≤ 1/100000) {e r : G.edge}
include a

theorem scale_min (j : G.J) : d ≤ a.scale j := a.right j

theorem center_ref (j : G.J) : ‖S.W N (a.anchor j)‖ ≤ 2*ρ*a.scale j := by
  have b := (a.early (a.edge j)).2
  exact (u.horizontal _).trans (by
    linarith only [b,a.center,mul_le_mul_of_nonneg_right a.le a.pd.le,
      mul_le_mul_of_nonneg_left (a.scale_min j) a.pos.le])

include p

theorem upper (j : G.J) :
    ‖a.ref j‖ ≤ 6*a.scale j ∧ |z N (a.ref j)| ≤ 35*(a.scale j)^2 :=
  p.cost_foot (a.seen_right j) (a.marked j).1 le_rfl ((a.inside _).trans (u.small _))

theorem lower (j : G.J) : a.scale j/5 ≤ ‖a.ref j‖ := by
  have hi := (a.marked j).1
  have tilt : |z N (G.B j).u| * S.Z N (a.anchor j) ≤ ‖a.ref j‖+‖S.W N (a.anchor j)‖ :=
    (le_div_iff₀ (p.alt_pos hi)).mp (Site.tilt p.unit (p.alt_pos hi) _)
  have size : a.scale j = ‖(G.B j).p‖+|z N (G.B j).u| := a.exact j
  have base : ‖(G.B j).p‖ ≤ ‖a.ref j‖ := ((G.B j).sizes _).1
  linarith only [base,size,tilt,a.scale_pos j,a.center_ref j,
    mul_le_mul_of_nonneg_right a.loose (a.scale_pos j).le,
    mul_le_mul_of_nonneg_left (p.height _ hi).1 (abs_nonneg (z N (G.B j).u))]

theorem altitude (j : G.J) : (a.scale j)^2/200 ≤ z N (a.ref j) := by
  obtain ⟨hi,hj⟩ := a.marked j
  have dot : |inner ℝ (S.W N (a.anchor j)) (h N (a.ref j))| ≤ 2*ρ*a.scale j*(6*a.scale j) :=
    (horizontal_dot p.unit _ _).trans (mul_le_mul (a.center_ref j) (a.upper p j).1
      (norm_nonneg _) ((norm_nonneg _).trans (a.center_ref j)))
  have eq := p.power (a.anchor j) (G.j j)
  change inner ℝ (S.W N (a.anchor j)) (h N (a.ref j)) +
    S.Z N (a.anchor j)*z N (a.ref j) - ‖a.ref j‖^2/2 = _ at eq
  have b := a.scale_pos j
  apply (mul_le_mul_iff_right₀ (p.alt_pos hi)).mp
  linarith only [eq,p.nonneg hi hj,(abs_le.mp dot).2,
    pow_le_pow_left₀ (by positivity) (a.lower p j) 2,
    mul_le_mul_of_nonneg_right (p.height _ hi).2 (sq_nonneg (a.scale j)),
    mul_le_mul_of_nonneg_right a.loose (sq_nonneg (a.scale j)),sq_nonneg (a.scale j)]

theorem above (j) : 0 < z N (a.ref j) :=
  (by have := a.scale_pos j; positivity : 0 < (a.scale j)^2/200).trans_le (a.altitude p j)

theorem slope_flat (j) : z N (a.L j) = 0 := by
  rw [L,Height.slope,map_smul,Height.right p.unit,smul_zero]

theorem slope_upper (j) : a.scale j*‖a.L j‖ ≤ 1200 := by
  have l : (1/200)*(a.scale j)^2 ≤ z N (a.ref j) := by linarith only [a.altitude p j]
  exact (slope_size (a.scale_pos j) (by norm_num) l
    ((h_bound p.unit _).trans (a.upper p j).1)).trans (by norm_num)

include cap

theorem tiny_scale (j) : a.scale j ≤ 1/10000 := by linarith only [a.max_scale p j,cap]

theorem horizontal_lower (j) : a.scale j/10 ≤ ‖h N (a.ref j)‖ := by
  have b := norm_add_le (h N (a.ref j)) (z N (a.ref j) • N)
  rw [Height.split,norm_smul,Real.norm_eq_abs,p.unit,mul_one] at b
  linarith only [b,a.lower p j,(a.upper p j).2,a.scale_pos j,
    mul_le_mul_of_nonneg_right (a.tiny_scale p cap j) (a.scale_pos j).le]

theorem slope_lower (j) : 1/400 ≤ a.scale j*‖a.L j‖ := by
  have m := a.above p j
  rw [L,Height.slope,norm_smul,Real.norm_eq_abs,abs_neg,abs_of_pos (inv_pos.mpr m),
    ← div_eq_inv_mul,← mul_div_assoc,le_div_iff₀ m]
  linarith only [(abs_le.mp (a.upper p j).2).2,
    mul_le_mul_of_nonneg_left (a.horizontal_lower p cap j) (a.scale_pos j).le,
    sq_nonneg (a.scale j)]

end Batch
end Voronoi.Exponent.NearFoot
