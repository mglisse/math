import Voronoi.TransverseRows.Setup

/-!
# Verifying the two scale conditions on a prepared sample
-/

namespace Voronoi.TransverseRows

open Finset Exponent Exponent.Count Exponent.Nearest Tier RadialKeys
open scoped Classical
noncomputable section

variable {d n m b h L k q : ℕ} {S : Sample R3 (some d)}
variable {A B C D G H J K c ε η τ θ : ℝ} {D₀ : DiameterRows.Scheme d}
variable {w : Finset S.label → ℝ} {tag : Breadth.Keys S q}
variable {P : Sample R3 (some d) → Prop}

theorem conditions (p : Prepared D₀ H J S) (t : Nearby.Turning A S)
    (s : TransverseCap.Scale C η) (g : TransverseCap.Modulus A C) (high : 10^8 ≤ J)
    (v : Breadth.Loans S η (10*C) w tag) :
    EqualBoxes.Protected S w η ∧ (∀ i ∈ S.M, S.d i ≤ w i) ∧
      PinnedScale.Law S w tag η (PinnedScale.factor C) := by
  refine ⟨EqualBoxes.protected_of_loans s g t p.cap v p.gap high,?_,
    PinnedScale.of_loans s g t p.cap high p.gap v⟩
  intro i m
  obtain ⟨_,u⟩ := v.cover _ m
  exact u.large

end
end Voronoi.TransverseRows
