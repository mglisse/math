import Voronoi.BoxAngles.Box

/-!
# Rays of translated centers in units of their own radii
-/

namespace Voronoi.BoxAngles

open Finset Exponent Exponent.Count Exponent.Nearest Height ContactOrder ShiftAngles
open scoped Classical
noncomputable section

variable {d n m b k : ℕ} {S : Sample R3 (some d)}
variable {i j l w : Finset S.label} {x y u v : S.label}
variable {X N B U O P Q : R3} {f : Frame R3} {p : Polar.Parameters R3 k}
variable {D c A C t r : ℝ} {a : Bool}

theorem Move.ray (w : Move S i j x y c)
    (s : Resolves S i j x y O c) (n : ‖normal S i x-f.N‖ ≤ c*turn S i j x)
    (t : ‖heading S i j x-f.T‖ ≤ 2*c) :
    NearAxes.Ray f c (turn S i j x) 1 ((S.r j)⁻¹ • (S.X j-O)) := by
  refine ⟨w.pos,w.cap,⟨by norm_num,by norm_num⟩,?_⟩
  have eq : (S.r j)⁻¹ • (S.X j-O) - (1:ℝ) • f.N - turn S i j x • f.T =
      (S.r j)⁻¹ • (S.Q j x - O) + (normal S i x-f.N) +
        (delta S i j x-turn S i j x • f.T) := by
    rw [center w.hit.mem x,add_sub_right_comm,smul_add,smul_smul,
      inv_mul_cancel₀ (S.positive_r _ w.hit.mem).ne',one_smul,one_smul,delta]
    abel
  rw [eq]
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) (w.near t)).trans ?_)
  have ft := s x (.inl rfl)
  rw [dist_eq_norm] at ft
  rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr (S.positive_r _ w.hit.mem)).le]
  linarith only [ft,n,mul_pos (w.pos.trans_le w.cap) w.pos]

end
end Voronoi.BoxAngles
