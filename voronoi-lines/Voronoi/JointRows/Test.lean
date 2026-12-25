import Voronoi.JointRows.Copies

/-!
# The geometric test from a matching
-/

namespace Voronoi.JointRows

open Finset Timeline Endpoint Log Exponent.Spatial Orders.Space Joint Exponent.Count
open scoped Classical
noncomputable section

variable {α β γ ι κ : Type} {s t l k m n b C D L r h : ℕ}
variable {u : ι → ℕ} {i j w : ι}

open LocalGrid GraphCopies StarTriples
variable {Z δ : Type} [Fintype Z] {V : Bool → Z → δ} {e : Z → Name γ ι}
variable {f : Family u α β} {d : α → Bool} {v : γ → α} {name : γ × γ → β}
variable {U : Finset (γ × γ)} {A : γ × γ → Finset ι} {p : γ → ι → ℝ}

variable [LinearOrder ι]

variable [Fintype ι] [Fintype γ] [Nonempty ι]

theorem geometric (g : f.Matching U v name) (t : Test f b L C)
    (m : Matches u (f.coord d ∘ v) A)
    (sub : ∀ e, (A e).Nonempty → e ∈ U)
    (used : ∀ e, ∀ i ∈ A e, f.row i = name e) :
    LocalRings.Geometric (f.coord d ∘ v) A L (b+1) C 100 := by
  intro Z δ _ e V R _ c o w
  have r (z) : labels (e z) ∈ U := by
    obtain ⟨i,im,_⟩ := (w z).1
    exact sub _ ⟨i,im⟩
  obtain ⟨x,mem,lt,near⟩ := probes m o w
  exact pay c g t r x (fun k z => used _ _ (mem k z)) lt near

end
end Voronoi.JointRows
