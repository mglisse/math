import Voronoi.RowScales.Series

/-!
# Passing to a set of rows near the reference point
-/

namespace Voronoi.RowScales

open Finset SpatialTree Exponent Exponent.Count Exponent.Spatial
open scoped Classical
noncomputable section

variable {E γ : Type} [MetricSpace E] {S : Finset E} {f : Levels S} {A B P : Node f}
variable {K H : ℝ} {D n m h b t : ℕ} {O : E}
variable {w : Node f → ℕ} {a : Fin m → γ → Node f} {T : Finset (Fin m)}

theorem selected [Nonempty γ] (ord : Branches.Traversal w) (o : Strips.Ordered w a)
    (k : 256 ≤ K) (pack : Packing (E × ℝ) (64*K+2) D)
    (cap : Strips.steps D (2*b) ≤ T.card) (close : ∀ i ∈ T, Around O (a i)) :
    ∃ (d : Annuli b K) (r : Fin b → Fin m),
      ∀ j u, size O (a (r j) u) ∈ Set.Icc (d.lo j) (d.hi j) := by
  let t := T.orderEmbOfFin rfl
  have v : Strips.Ordered w (a ∘ t) := fun i j h => o _ _ (t.strictMono h)
  obtain ⟨d,r,h⟩ := series ord v k pack cap (fun i => close _ (T.orderEmbOfFin_mem rfl i))
  exact ⟨d,t ∘ r,h⟩

end
end Voronoi.RowScales
