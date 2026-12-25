import Voronoi.TravelNet.Classes

/-!
# Combining sparse covers over the representatives
-/

namespace Voronoi.TravelNet

open Finset Exponent Exponent.Count Grouping Synchrony
open scoped Classical
noncomputable section

variable {α : Type} [Fintype α] {F : α → α → Prop} {x : α}
variable {P : Edges F → R3} {w : Edges F → ℝ} {e f k : Edges F}
variable {B q n : ℕ} {S : Finset (Edges F)} {g : Edges F → Edges F}

theorem collect [DecidableEq α] (p : Data P w) (pack : Spatial.Packing (R3 × ℝ) 201000000 B)
    (test : ∀ k, Sparse univ (group P w k) q n) :
    Sparse univ F q (B*2*n) := by
  obtain ⟨S,g,t⟩ := p.centers
  exact Sparse.collect (around g) (group P w) (bound p t pack) (cover p t) test

end
end Voronoi.TravelNet
