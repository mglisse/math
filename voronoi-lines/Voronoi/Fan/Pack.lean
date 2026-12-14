import Voronoi.Fan.Basic

/-!
# An absolute bound on the number of sources with the same nearest neighbor
-/

namespace Voronoi.Fan

open Finset Exponent Exponent.Nearest Arbitrary Set Filter
open scoped Classical Topology
noncomputable section

variable {α : Type} {L B : α → Site R3} {S T U V : Finset α}
variable {i j k l : α} {x y z p v w e : R3} {t r s : ℝ} {a b d m n G : ℕ}

def unit (v : R3) := ‖v‖⁻¹ • v

theorem unit_norm (h : v ≠ 0) : ‖unit v‖ = 1 := by
  simp [unit,norm_smul,norm_ne_zero_iff.mpr h]

theorem far (h : v ≠ 0) (a : ‖v‖ ≤ ‖w‖) (b : ‖w‖ ≤ ‖w-v‖) :
    1 ≤ dist (unit w) (unit v) := by
  have p := norm_pos_iff.mpr h
  have g : w ≠ 0 := norm_pos_iff.mp (p.trans_le a)
  have f : (‖w‖-‖v‖) • unit w + ‖v‖ • (unit w - unit v) = w-v := by
    rw [sub_smul,smul_sub]
    unfold unit
    rw [smul_inv_smul₀ (norm_ne_zero_iff.mpr g),smul_inv_smul₀ p.ne']
    abel
  have r := norm_add_le ((‖w‖-‖v‖) • unit w) (‖v‖ • (unit w - unit v))
  rw [f,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr a),
    abs_of_nonneg (norm_nonneg _),unit_norm g,mul_one,← dist_eq_norm (unit w)] at r
  exact le_of_mul_le_mul_left (by linarith only [b,r] :
    ‖v‖*1 ≤ ‖v‖*dist (unit w) (unit v)) p

def Capacity (d : ℕ) :=
  ∀ {α : Type} (T : Finset α) (f : α → R3), (∀ i ∈ T, f i ≠ 0) →
    (∀ i ∈ T, ∀ j ∈ T, i ≠ j → ‖f i‖ ≤ ‖f i - f j‖) → T.card ≤ d

theorem capacity : ∃ d, Capacity d := by
  obtain ⟨U,_,fin,cover⟩ := (isCompact_sphere (0:R3) 1).finite_cover_balls
    (by norm_num : (0:ℝ) < 1/2)
  refine ⟨fin.toFinset.card,?_⟩
  intro α T f nz sep
  refine pay_one (P:=fun i u => dist (unit (f i)) u < 1/2) ?_ ?_
  · intro i m
    have mem : unit (f i) ∈ Metric.sphere (0:R3) 1 := by simp [unit_norm (nz i m)]
    obtain ⟨u,hu,b⟩ := Set.mem_iUnion₂.mp (cover mem)
    exact ⟨u,fin.mem_toFinset.mpr hu,b⟩
  intro i mi j mj u _ hi hj
  by_contra q
  have c : dist (unit (f i)) (unit (f j)) < 1 := by
    linarith only [hi,hj,dist_triangle_right (unit (f i)) (unit (f j)) u]
  rcases le_total ‖f j‖ ‖f i‖ with a|a
  · exact c.not_ge (far (nz j mj) a (sep i mi j mj q))
  · rw [dist_comm] at c
    exact c.not_ge (far (nz i mi) a (sep j mj i mi (Ne.symm q)))

end
end Voronoi.Fan
