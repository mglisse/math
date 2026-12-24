import Voronoi.Vane.Range

/-!
# The actual observations in the chosen frame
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

variable {E V₀ : Finset ι} {d : Fin n → ι → ℝ} {Y₀ : Fin n → ι → R3}
variable {u₀ v₀ : ι → Site R3} {σ : Bool}

structure Ready (E : Finset ι) (g : Frame R3) (l z : Fin n → ℝ)
    (u₀ v₀ : ι → Site R3) (Y₀ : Fin n → ι → R3) (d : Fin n → ι → ℝ) : Prop where
  windows : Axial.Windows patternFormat l z
  pos : ∀ i, ∀ x ∈ E, 0 < d i x
  pair : ∀ i, ∀ x ∈ E, Framed g (l i) (u₀ x) ∧ Framed g (l i) (v₀ x)
  aim : ∀ i, ∀ x ∈ E, ∀ X, dist X (Y₀ i x) ≤ d i x/200 → Aim g (l i) (z i) X (d i x)

theorem Ready.here (h : Ready E g l z u₀ v₀ Y₀ d) (i : Fin n) (x : ι) (m : x ∈ E) :
    Aim g (l i) (z i) (Y₀ i x) (d i x) := by
  apply h.aim i x m
  rw [dist_self]
  exact div_nonneg (h.pos i x m).le (by norm_num)

theorem Panel.ready (h : Panel E f u₀ v₀ Y₀ d) (v : E.Nonempty)
    (w : ∀ i, ∀ x ∈ E, face f (Y₀ i x) = σ) :
    ∃ l z, Ready E (turn f σ) l z u₀ v₀ Y₀ d := by
  obtain ⟨l,z,r⟩ := h.toTable.range v
  refine ⟨l,z,r.window,?_,?_,?_⟩
  · exact h.pos
  · exact fun i x m => ⟨framed (h.pair r i m).1 σ,framed (h.pair r i m).2 σ⟩
  intro i x m X t
  exact aim (h.pair r i m).1 (h.orth i x m) (h.dist i x m)
    (h.unit i x m) (h.small i x m) (w i x m) (h.pos i x m)
    (by linarith only [r.window.pos i,r.start i x m]) (r.stop i x m) t

end
end Voronoi.Vane
