import Voronoi.Vane.Windows

/-!
# A panel of observations about a common pole
-/

namespace Voronoi.Vane

open Finset Exponent Exponent.Nearest Departure Arena
open scoped Classical
noncomputable section

variable {f : Frame R3} {A B t r s δ K M α β ω θ : ℝ} {O X Y N P Q U V : R3}
variable {ι : Type} {L L' : ι → Site R3} {a b c d i j : ι}
variable {I : Finset ι} {u v w : Site R3}
variable {n m k h : ℕ} {l z : Fin n → ℝ} {e : Fin m ↪o Fin n} 

variable {g : Frame R3} {C D H L : ℝ} {a₁ a₂ : Fin n → ℝ}

variable {E V₀ : Finset ι} {d : Fin n → ι → ℝ} {Y₀ : Fin n → ι → R3}
variable {u₀ v₀ : ι → Site R3} {σ : Bool}

def Tilt (f : Frame R3) (u : Site R3) (α : ℝ) :=
  ‖u.u-f.e‖ ≤ accuracy ∧ 100*|inner ℝ u.u f.N| ≤ accuracy*α

/-- Both directions are controlled at the smallest turn in the
whole panel, even if it is observed on another edge. -/
structure Panel (E : Finset ι) (f : Frame R3) (u₀ v₀ : ι → Site R3)
    (Y₀ : Fin n → ι → R3) (d : Fin n → ι → ℝ) : Prop extends Table E d where
  unit : ∀ i, ∀ x ∈ E, ‖Y₀ i x‖ = 1
  orth : ∀ i, ∀ x ∈ E, inner ℝ (u₀ x).u (Y₀ i x) = 0
  dist : ∀ i, ∀ x ∈ E, ‖Y₀ i x-f.N‖ = d i x
  tilt : ∀ i, ∀ x ∈ E, ∀ y ∈ E, Tilt f (u₀ y) (d i x) ∧ Tilt f (v₀ y) (d i x)

namespace Panel
variable (p : Panel E f u₀ v₀ Y₀ d)
include p

theorem sub (k : V₀ ⊆ E) (t : Fin m ↪o Fin n) :
    Panel V₀ f u₀ v₀ (Y₀ ∘ t) (d ∘ t) :=
  ⟨p.toTable.sub k t,fun _ _ h => p.unit _ _ (k h),fun _ _ h => p.orth _ _ (k h),
    fun _ _ h => p.dist _ _ (k h),fun _ _ h _ z => p.tilt _ _ (k h) _ (k z)⟩

theorem pair {x : ι} (g : Range E d l z) (i : Fin n) (w : x ∈ E) :
    Framed f (l i) (u₀ x) ∧ Framed f (l i) (v₀ x) := by
  have a := p.tilt i x w x w
  exact ⟨g.framed a.1.1 (fun _ _ m => (p.tilt _ _ m x w).1.2) i,
    g.framed a.2.1 (fun _ _ m => (p.tilt _ _ m x w).2.2) i⟩

end Panel

end
end Voronoi.Vane
