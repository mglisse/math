import Voronoi.Strips.Inside
import Voronoi.Strips.Blocks

/-!
# Sorting rows by their largest radius
-/

namespace Voronoi.Strips

open Finset SpatialTree Exponent Exponent.Count Exponent.Spatial
open scoped Classical
noncomputable section

variable {E ι γ β : Type} [MetricSpace E] {S : Finset E} {f : Levels S} {A B C : Node f}
variable {K H R : ℝ} {D n m h b t : ℕ} {O : E}
variable {w : Node f → ℕ} {a : Fin m → γ → Node f} {T : Finset (Fin m)}

def steps (D b : ℕ) := (b+1)*(4*D+1)

theorem peaks [Fintype γ] [Nonempty γ] (a : Fin m → γ → Node f) (cap : steps D b ≤ m) :
    ∃ (B : Fin (b+1) → Finset (Fin m)) (p : Fin (b+1) → ℕ),
      Monotone p ∧ (∀ j, 4*D < (B j).card) ∧
      (∀ j, ∀ i ∈ B j, ∀ u, (a i u).radius ≤ f.scale (p j)) ∧
      ∀ j : Fin b, ∀ i ∈ B j.succ, ∃ u, p j.castSucc ≤ (a i u).height := by
  choose v _ high using fun i => exists_max_image univ (fun u => (a i u).height) univ_nonempty
  obtain ⟨B,p,o,c,u,l⟩ := blocks (fun i => (a i (v i)).height) (show (b+1)*(4*D+1) ≤ m from cap)
  refine ⟨B,p,o,c,?_,?_⟩
  · intro j i e x
    exact f.strict.monotone ((high i x (mem_univ _)).trans (u j i e))
  intro j i e
  exact ⟨v i,l j.castSucc j.succ Fin.castSucc_lt_succ i e⟩

end
end Voronoi.Strips
