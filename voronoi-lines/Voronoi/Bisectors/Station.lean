import Voronoi.Bisectors.Correct

/-!
# The station comparison on a suitable ruling
-/

namespace Voronoi.Bisectors

open Finset Filter Exponent Envelope
open scoped Classical Topology
noncomputable section

variable {a b k : Site R3} {X Y V W U H O : R3} {f : Frame R3}
variable {s d t r z m n u v w y : ℝ} {C : Sheet}

def Strong (a b k : Site R3) (X : R3) :=
  4*‖a.foot X-b.foot X‖ < |k.station (a.residual X)|

theorem corrected (g : Data a b O f s d r) (p : a.score X = b.score X) :
    ∃ V, a.score (X+V) = b.score (X+V) ∧ inner ℝ V f.N = 0 ∧
      ‖V-a.residual X‖ ≤ 2*‖a.foot X-b.foot X‖ := by
  let H := a.foot X-b.foot X
  let scale := d/(2*s)
  let V := normal a b X - scale • turn f H
  have n : inner ℝ V f.N = 0 := by
    unfold V
    rw [inner_sub_left,real_inner_smul_left,turn_component,
      normal_component g]
    exact sub_self _
  have j : inner ℝ H V = 0 := by
    unfold V
    rw [inner_sub_right,real_inner_smul_right,turn_perp,normal_perp p,mul_zero,sub_zero]
  refine ⟨V,g.slip p n j,n,?_⟩
  have e : V-a.residual X = (2:ℝ)⁻¹ • H - scale • turn f H := by
    unfold V normal H
    abel
  have ps := g.positive
  have i : 0 ≤ scale := div_nonneg g.zero (by positivity)
  have k : scale ≤ 1/2 := (div_le_iff₀ (by positivity : 0 < 2*s)).mpr (by linarith [g.order])
  rw [e]
  apply (norm_sub_le _ _).trans
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg i,
    abs_of_pos (by norm_num : (0:ℝ) < 2⁻¹)]
  change _ ≤ 2*‖H‖
  have bound := mul_le_mul k (turn_size f H) (norm_nonneg _) (by norm_num)
  linarith only [bound,norm_nonneg H]

theorem station_lipschitz (a : Site R3) (X V : R3) :
    |a.station V - a.station X| ≤ ‖V-X‖ := by
  rw [Site.station,Site.station,← inner_sub_right]
  exact (abs_real_inner_le_norm _ _).trans_eq (by rw [a.unit,one_mul])

theorem Strong.compare (h : Strong a b k X)
    (u : ‖V-a.residual X‖ ≤ 2*‖a.foot X-b.foot X‖) :
    |a.station V| < |k.station V| := by
  have p := (station_lipschitz a _ _).trans u
  have m : a.station (a.residual X) = 0 := a.residual_orth X
  rw [m,sub_zero] at p
  have v := (station_lipschitz k _ _).trans u
  have q := (abs_sub_abs_le_abs_sub (k.station (a.residual X)) (k.station V)).trans_eq
    (abs_sub_comm ..)
  unfold Strong at h
  linarith

theorem scaled (l : |a.station (t • V)| < |k.station (t • V)|) :
    (a.station V)^2 ≤ (k.station V)^2 := by
  simp only [Site.station,real_inner_smul_right,abs_mul] at l
  have m := lt_of_mul_lt_mul_left l (abs_nonneg _)
  rw [← sq_abs,← sq_abs (k.station V)]
  exact pow_le_pow_left₀ (abs_nonneg _) m.le _

end
end Voronoi.Bisectors
