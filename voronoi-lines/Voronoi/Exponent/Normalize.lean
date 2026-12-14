import Voronoi.Exponent.Orders

/-!
# Normalizing a positive band at the origin

Useful for either diameter or height. Sites, radii, contact
diameters, horizontal projections, heights and supporting feet
change units simultaneously.
-/

namespace Voronoi.Exponent.Nearest

open Finset Height

variable {χ : Option ℕ}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {q : ℕ} {S : Sample E χ} {C H D : ℝ} {N : E}
variable {i : Finset S.label} {x : S.label}

theorem Solved.normalize {P Q : Sample E → Prop} (next : Solved Q q)
    (sub : ∀ S, P S → Represents Q S) : Solved P q := by
  obtain ⟨b,t⟩ := next
  refine ⟨b,?_⟩
  intro u pu
  obtain ⟨h,a,D,d,s⟩ := t u pu
  exact ⟨h,a,D,d,fun S p => Solved.apply_rep s (sub S p)⟩

namespace Sample

variable (S) (p : 0 < D)

noncomputable abbrev scaled := S.inUnits 0 p

theorem scaled_X (i) : (S.scaled p).X i = D⁻¹ • S.X i := by
  change Site.moved 0 D (S.X i) = _
  rw [Site.moved,sub_zero]

theorem scaled_d (i) : (S.scaled p).d i = S.d i/D := rfl
theorem scaled_r (i) : (S.scaled p).r i = S.r i/D := rfl
theorem scaled_u (x) : ((S.scaled p).L x).u = (S.L x).u := rfl

theorem scaled_Z (N i) : (S.scaled p).Z N i = S.Z N i / D := by
  rw [Z,scaled_X,map_smul,smul_eq_mul,div_eq_inv_mul,Z]

theorem scaled_W (N i) : ‖(S.scaled p).W N i‖ = ‖S.W N i‖ / D := by
  rw [W,scaled_X,map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr p),
    div_eq_inv_mul,W]

theorem scaled_Q (i x) : ‖(S.scaled p).Q i x‖ = ‖S.Q i x‖ / D := by
  change ‖((S.L x).inUnits 0 D).foot (Site.moved 0 D (S.X i))‖ = _
  rw [Site.inUnits_foot,Site.moved,sub_zero,norm_smul,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr p),div_eq_inv_mul,Q]

end Sample

theorem Positioned.scaled (a : Positioned S) (p : 0 < D) : Positioned (S.scaled p) := by
  intro i hi x hx
  rw [Sample.scaled_Q,Sample.scaled_d,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (a i hi x hx) p.le

theorem normal_band (p : 0 < D) {t : ℝ} (h : t ∈ Set.Icc D (2*D)) :
    t/D ∈ Set.Icc (1:ℝ) 2 :=
  ⟨(one_le_div p).mpr h.1,(div_le_iff₀ p).mpr h.2⟩

end Voronoi.Exponent.Nearest
