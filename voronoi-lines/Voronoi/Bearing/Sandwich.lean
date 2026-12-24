import Voronoi.Bearing.Move

/-!
# A linear comparison on the arc between two normals
-/

namespace Voronoi.Bearing

open Finset Exponent Exponent.Nearest Departure Arena
open scoped Classical
noncomputable section

variable {f : Frame R3} {A B t r s δ K M α β ω θ : ℝ} {O X Y N P Q U V : R3}
variable {ι : Type} {L L' : ι → Site R3} {a b c d i j : ι}
variable {I : Finset ι} {u v w : Site R3}
variable {n m k h : ℕ} {l z : Fin n → ℝ} {e : Fin m ↪o Fin n} {p q : Fin n}

variable {F : Fin n → ι → ℝ}

variable {C D G H : ℝ}

theorem right (a : Cone f A B N α) (b : Cone f C D P β) (g : 10*α ≤ β)
    (t : ‖V‖/2 ≤ inner ℝ V f.T) :
    inner ℝ N V + β*‖V‖/4 ≤ inner ℝ P V := by
  have x := (abs_le.mp (a.err V)).2
  have y := (abs_le.mp (b.err V)).1
  unfold Axial.view at x y
  linarith only [x,y,mul_le_mul_of_nonneg_left t (show 0 ≤ β-α by linarith only [a.pos,g]),
    mul_le_mul_of_nonneg_right g (norm_nonneg V),mul_nonneg a.pos.le (norm_nonneg V)]

theorem left (a : Cone f A B N α) (b : Cone f C D P β) (g : 10*α ≤ β)
    (t : inner ℝ V f.T ≤ -‖V‖/2) :
    inner ℝ P V + β*‖V‖/4 ≤ inner ℝ N V := by
  have x := (abs_le.mp (a.err V)).1
  have y := (abs_le.mp (b.err V)).2
  unfold Axial.view at x y
  linarith only [x,y,mul_le_mul_of_nonneg_left t (show 0 ≤ β-α by linarith only [a.pos,g]),
    mul_le_mul_of_nonneg_right g (norm_nonneg V),mul_nonneg a.pos.le (norm_nonneg V)]

theorem tangent (a : Cone f A B N α) (v : Across f V)
    (t : |inner ℝ N V| ≤ ‖V‖/4) :
    ‖V‖/2 ≤ inner ℝ V f.T ∨ inner ℝ V f.T ≤ -‖V‖/2 := by
  have e := near a V
  have c : |inner ℝ V f.N| ≤ ‖V‖/3 := by
    rw [abs_le]
    constructor <;> linarith only [(abs_le.mp e).1,(abs_le.mp e).2,
      (abs_le.mp t).1,(abs_le.mp t).2,norm_nonneg V]
  unfold Across at v
  have d : ‖V‖/2 ≤ |inner ℝ V f.T| := by
    linarith only [f.norm_bound V,v,c,norm_nonneg V]
  exact (le_abs.mp d).imp id (fun h => by linarith only [h])

theorem sandwich (a : Cone f A B N α) (b : Cone f C D P β) (c : Cone f G H Q ω)
    (g : 10*α ≤ β) (h : 10*β ≤ ω) (v : Across f V)
    (x : inner ℝ N V ≤ 0) (y : inner ℝ Q V ≤ 0) : inner ℝ P V ≤ 0 := by
  by_contra! w
  have e : |inner ℝ P V| ≤ ‖V‖/4 := by
    rw [abs_of_pos w]
    linarith only [x,(abs_le.mp (near a V)).1,(abs_le.mp (near b V)).2,norm_nonneg V]
  rcases tangent b v e with t|t
  · linarith only [y,right b c h t,w,mul_nonneg c.pos.le (norm_nonneg V)]
  · linarith only [x,left a b g t,w,mul_nonneg b.pos.le (norm_nonneg V)]

end
end Voronoi.Bearing
