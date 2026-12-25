import Voronoi.EqualBoxes.Actual

/-!
# Transverse directions give protection at every borrowed scale
-/

namespace Voronoi.EqualBoxes

open Finset Exponent Exponent.Count Exponent.Nearest Compression ContactOrder LocalKeys TurnKeys GraphCopies PlaneCopies Tier RadialKeys
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {K G D A c M H R : ℝ}
variable {U N O P Q : R3} {σ : Bool → Bool}
variable {I I' : Finset S.label} {l l' : S.label}
variable {p : Finset S.label → R3 × ℝ} {w : Finset S.label → ℝ}
variable {B η ε C : ℝ}
variable {D₀ : DiameterRows.Scheme d} {F₀ : Finset (Finset S.label)}

theorem protected_of_loans {tag : Breadth.Keys S n}
    (scale : TransverseCap.Scale C η) (g : TransverseCap.Modulus A C)
    (tr : Nearby.Turning A S) (cap : Breadth.Common S 1)
    (loans : Breadth.Loans S η B w tag) (bands : Breadth.BandGap H S)
    (high : 10^8 ≤ H) : Protected S w η := by
  intro i m ne j l t x u y v
  obtain ⟨_,f⟩ := loans.cover _ m
  refine lt_of_not_ge ?_
  intro b
  exact ne (TransverseCap.increase scale g high m u l v (tr _ m) f
    (cap _ m _ u _ l _ v) b (bands _ m _ l t)).1

theorem protected_self (S : Sample R3 (some d)) (η : ℝ) : Protected S S.d η :=
  fun _ _ ne => (ne rfl).elim

end
end Voronoi.EqualBoxes
