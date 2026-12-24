import Voronoi.Vane.Interval

/-!
# Choosing disjoint slope windows after taking a sublist
-/

namespace Voronoi.Vane

open Finset Exponent Exponent.Nearest Departure Arena
open scoped Classical
noncomputable section

variable {f : Frame R3} {A B t r s δ K M α β ω θ : ℝ} {O X Y N P Q U V : R3}
variable {ι : Type} {L L' : ι → Site R3} {a b c d i j : ι}
variable {I : Finset ι} {u v w : Site R3}
variable {n m k h : ℕ} {l z : Fin n → ℝ} {e : Fin m ↪o Fin n} {p q : Fin n}

variable {g : Frame R3} {C D H L : ℝ} {a₁ a₂ : Fin n → ℝ}

variable {E : Finset ι} {d : Fin n → ι → ℝ}

theorem Table.range (h : Table E d) (v : E.Nonempty) : ∃ l z, Range E d l z := by
  choose i a b using fun k => exists_min_image E (d k) v
  choose j c t using fun k => exists_max_image E (d k) v
  refine ⟨fun k => d k (i k)/32, fun k => width*d k (j k),
    fun k => ⟨_,a k,by ring⟩,?_,?_,?_⟩
  · intro k x w
    linarith only [b k x w]
  · intro k x w
    linarith only [t k x w,h.pos k _ (c k),
      mul_le_mul_of_nonneg_right wide (h.pos k _ (c k)).le]
  refine waves (fun k => div_pos (h.pos k _ (a k)) (by norm_num)) ?_ ?_ ?_
  · intro k
    linarith only [h.small k _ (a k)]
  · intro k
    exact mul_le_mul_of_nonneg_left (by linarith only [h.pos k _ (a k),t k _ (a k)])
      (by linarith only [wide] : 0 ≤ width)
  intro k p w
  have g := h.gap w _ (c k) _ (a p)
  unfold rate at g
  linarith only [g,h.pos p _ (a p)]

theorem Range.framed (h : Range E d l z)
    (a : ‖u.u-f.e‖ ≤ accuracy) (b : ∀ i, ∀ x ∈ E, 100*|inner ℝ u.u f.N| ≤ accuracy*d i x)
    (i : Fin n) : Framed f (l i) u := by
  obtain ⟨x,v,w⟩ := h.min i
  have y := b i x v
  rw [w] at y
  exact ⟨a,by linarith only [y,abs_nonneg (inner ℝ u.u f.N)]⟩

end
end Voronoi.Vane
