import Voronoi.LocalAdvice.Order

/-!
# At most one exceptional window for each pair of labels
-/

namespace Voronoi.LocalAdvice

open Finset Exponent Exponent.Nearest Departure Arena Reach
open scoped Classical
noncomputable section

variable {f : Frame R3} {A B t r s δ K M α θ : ℝ} {O X N P Q : R3}
variable {ι : Type} {L L' : ι → Site R3} {a b c i j : ι} {u v w : Site R3}
variable {n m k h : ℕ} {l z : Fin n → ℝ} {e : Fin m ↪o Fin n} {p q : Fin n}

def readAt (L : ι → Site R3) (s : ℝ) (N : R3) (i : ι) := s*inner ℝ (L i).u N

theorem consistent (w : Axial.Windows patternFormat l z) (x : ∀ p, Aligned f (l p) (L i))
    (y : ∀ p, Aligned f (l p) (L j)) (sg : |s| = 1) :
    Usually 1 (fun p => ∀ N α, Aim f (l p) (z p) N α →
      readAt L s N i ≤ readAt L s N j →
      signed s (Axial.stat f L l) p i ≤ signed s (Axial.stat f L l) p j) := by
  have r : Usually 1 (fun p => ∀ t ∈ Set.Icc (l p) (z p), f.Stable ((L j).u-(L i).u) t) :=
    one_loss (fun _ _ => w.toSpans.unique)
  exact r.imp (fun p h _ _ a => signed_at (x p) (y p) (w.pos p) a h sg)

end
end Voronoi.LocalAdvice
