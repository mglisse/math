import Voronoi.Axial.Rotate

/-!
# The comparison order is independent of the four-site coordinate change
-/

namespace Voronoi.Axial

open Exponent
open scoped Classical
noncomputable section

open Set
variable {f g : Frame R3} {i j k l a b c d : Site R3}
variable {O P Q u v w p q z X Y Z V : R3}
variable {U m n x y s t r R D H J K L M A B C α β γ ε η θ τ σ δ ρ : ℝ}
variable {F : Format} {n : ℕ} {l₀ z₀ : Fin n → ℝ}

structure Tilt (f g : Frame R3) (θ δ : ℝ) : Prop where
  pos : 0 < θ
  size : θ ≤ 1
  pd : 0 < δ
  tiny : δ ≤ tol
  north : ‖g.N-f.N‖ ≤ 2*δ*θ
  east : ‖g.T-f.T‖ ≤ 2*δ

namespace Tilt
variable (G : Tilt f g θ δ)
include G

theorem tilt (small : |inner ℝ i.u f.N| ≤ δ*θ) :
    |inner ℝ i.u g.N| ≤ 1000*δ*θ := by
  have b := abs_real_inner_le_norm i.u (g.N-f.N)
  rw [inner_sub_right,i.unit,one_mul] at b
  have d := abs_sub (inner ℝ i.u g.N - inner ℝ i.u f.N) (-inner ℝ i.u f.N)
  rw [sub_neg_eq_add,sub_add_cancel,abs_neg] at d
  linarith only [b,d,G.north,small,mul_pos G.pd G.pos]

theorem change (v : R3) : |view g θ v - view f θ v| ≤ 4*δ*θ*‖v‖ := by
  have a := (abs_real_inner_le_norm v (g.N-f.N)).trans
    (mul_le_mul_of_nonneg_left G.north (norm_nonneg _))
  have b := (abs_real_inner_le_norm v (g.T-f.T)).trans
    (mul_le_mul_of_nonneg_left G.east (norm_nonneg _))
  rw [inner_sub_right] at a b
  rw [show view g θ v - view f θ v = (inner ℝ v g.N - inner ℝ v f.N) +
    θ*(inner ℝ v g.T - inner ℝ v f.T) by unfold view; ring]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_of_pos G.pos]
  linarith only [a,mul_le_mul_of_nonneg_left b G.pos.le]

theorem before (cap : η ≤ 1000*δ) (ni : ‖i.u-g.e‖ ≤ η) (nj : ‖j.u-g.e‖ ≤ η)
    (ti : |inner ℝ i.u f.N| ≤ δ*θ) (tj : |inner ℝ j.u f.N| ≤ δ*θ)
    (ne : i.u ≠ j.u) (le : view f θ j.u ≤ view f θ i.u) :
    Before g j i θ η (1000*δ) := by
  refine ⟨ni,nj,G.tilt ti,G.tilt tj,?_⟩
  intro stable
  have small : 1000*δ ≤ 1/1000 := by
    have := G.tiny
    unfold tol at this
    linarith only [this]
  have pd : 0 < 1000*δ := by linarith only [G.pd]
  have a : Angular.Small g i (1000*δ) θ := ⟨ni.trans cap,G.tilt ti⟩
  have b : Angular.Small g j (1000*δ) θ := ⟨nj.trans cap,G.tilt tj⟩
  have w : Angular.Window (1000*δ) θ 0 :=
    ⟨pd.le,small,G.pos,G.size,by rw [abs_zero]; exact (mul_pos pd G.pos).le⟩
  have d := Angular.spread a b w stable
  rw [← view_eq] at d
  have v := G.change (i.u-j.u)
  have z := mul_pos G.pos (norm_pos_iff.mpr (sub_ne_zero.mpr ne))
  by_contra! h
  rw [abs_of_nonpos h] at d
  have r : 0 ≤ view f θ (i.u-j.u) := by rw [view_sub]; exact sub_nonneg.mpr le
  linarith only [d,(abs_le.mp v).1,r,z,mul_le_mul_of_nonneg_right small z.le]

end Tilt

end
end Voronoi.Axial
