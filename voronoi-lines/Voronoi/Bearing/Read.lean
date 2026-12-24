import Voronoi.Bearing.Same

/-!
# Reading an order comparison at the actual normal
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

theorem Regular.read (x : Regular f A B V) (v : Across f V) (b : 0 < A)
    (h : Cone f A B N α) (y : |s| = 1) (d : 0 ≤ s*Axial.view f (4*A) V) :
    α*‖V‖ ≤ 4*(s*inner ℝ N V) := by
  by_cases ne : V = 0
  · simp [ne]
  have z := x.sign v b h ne y d
  have t := spread v (x α ⟨by linarith only [h.start,b],by linarith only [h.stop,h.pos]⟩)
    h.pos.le (by linarith only [h.small])
  have e := h.err V
  have p := mul_nonneg h.pos.le (norm_nonneg V)
  have w : |s*Axial.view f α V| = |Axial.view f α V| := by rw [abs_mul,y,one_mul]
  rw [← w,abs_of_pos z] at t
  rcases Arena.signs y with rfl|rfl <;>
    linarith only [t,p,(abs_le.mp e).1,(abs_le.mp e).2]

theorem Regular.large (x : Regular f A B V) (v : Across f V) (h : Cone f A B N α) :
    α*‖V‖ ≤ 4*|inner ℝ N V| := by
  have g : A ≤ α := by linarith only [h.start,h.pos]
  have t := spread v (x α ⟨g,by linarith only [h.stop,h.pos]⟩)
    h.pos.le (by linarith only [h.small])
  have e := h.err V
  have a : |Axial.view f α V| ≤ |inner ℝ N V| + α*‖V‖/20 := by
    rw [← sub_sub_cancel (inner ℝ N V) (Axial.view f α V)]
    exact (abs_sub _ _).trans (add_le_add le_rfl e)
  linarith only [a,t,mul_nonneg h.pos.le (norm_nonneg V)]

theorem Regular.persist (x : Regular f A B V) (v : Across f V) (b : 0 < A)
    (h : Cone f A B N α) (y : |s| = 1) (d : 0 < s*inner ℝ N V) :
    0 < s*Axial.view f (4*A) V := by
  by_contra! w
  have a := x.read v b h (show |-s| = 1 by rw [abs_neg,y])
    (by rw [neg_mul]; exact neg_nonneg_of_nonpos w)
  rw [neg_mul] at a
  linarith only [a,d,mul_nonneg h.pos.le (norm_nonneg V)]

end
end Voronoi.Bearing
