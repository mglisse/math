import Voronoi.Bearing.Slice
import Voronoi.Departure.Regular

/-!
# Regular steps for an unperturbed vector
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

def Regular (f : Frame R3) (A B : ℝ) (V : R3) :=
  ∀ t ∈ Set.Icc A B, f.Stable V t

theorem usually (x : Axial.Windows patternFormat l z) (f : Frame R3) (V : R3) :
    Reach.Usually 1 (fun k => Regular f (l k) (z k) V) :=
  Departure.one_loss (fun _ _ => x.toSpans.unique)

theorem spread (v : Across f V) (x : f.Stable V t) (p : 0 ≤ t) (a : t ≤ 1) :
    t*‖V‖ ≤ 3*|Axial.view f t V| := by
  rw [Axial.view_eq]
  have z := x.resolve p a (show |(0:ℝ)| ≤ t/2 by rw [abs_zero]; positivity)
  unfold Across at v
  linarith only [z,mul_le_mul_of_nonneg_left v p,mul_nonneg p (norm_nonneg V)]

theorem Regular.sign (v : Across f V) (x : Regular f A B V) (b : 0 < A)
    (h : Cone f A B N α) (ne : V ≠ 0) (y : |s| = 1)
    (d : 0 ≤ s*Axial.view f (4*A) V) : 0 < s*Axial.view f α V := by
  refine Departure.positive (x:=A) (r:=α) (fun u => s*Axial.view f u V)
    (by unfold Axial.view; fun_prop) ?_
    ⟨by linarith only [b],by linarith only [b,h.start]⟩
    ⟨by linarith only [b,h.start],le_rfl⟩ d
  intro t m
  have p := b.trans_le m.1
  have g : t ≤ B := by linarith only [m.2,h.stop,h.pos]
  have k := spread v (x t ⟨m.1,g⟩) p.le (by linarith only [m.2,h.small])
  apply mul_ne_zero (show s ≠ 0 by rintro rfl; norm_num at y)
  intro w
  rw [w,abs_zero,mul_zero] at k
  exact (mul_pos p (norm_pos_iff.mpr ne)).not_ge k

end
end Voronoi.Bearing
