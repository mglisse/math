import Voronoi.Interleave
import Voronoi.ContactOrder.Both

/-!
# Annular graph tests at any fixed logarithmic depth

The long chord test has constant cost. All dependence on the
graph size in the short case comes from the motion and angle tests.
-/

namespace Voronoi.OneBand

open Finset Exponent Exponent.Count Nearest Budget ContactOrder
open scoped Classical
noncomputable section

open Endpoint Timeline
variable {χ : Option ℕ} {J b k n q m d L : ℕ}
variable {S : Sample R3 χ} {f : ℕ → ℕ}

open Short

theorem density (c : Agreement.Bound J f) : Agreement.Bound J (fun h => Orders.density (f h)) :=
  (Agreement.Bound.const _).mul (c.mul (Agreement.Bound.const _))

theorem fee_bound {M : Motion χ} {Z : Angles χ}
    (p : ∀ b, Agreement.Bound J (M.price b)) (z : Agreement.Bound J Z.labels)
    (b L : ℕ) : Agreement.Bound J (ContactOrder.fee M Z b L) :=
  (Agreement.Bound.const L).mul (density ((Agreement.Bound.const (2^b)).mul (z.add (p _))))

theorem weak_tests (d J : ℕ) : ContactOrder.Test (some d) (Agreement.Bound J) := by
  obtain ⟨V,u⟩ := Interleave.motion (some d) J
  obtain ⟨Z,t⟩ := Interleave.angles (some d)
  have x := ((checks d).test (single_test d)).long_test
  exact x.test_with V Z (fun C n L =>
    (Agreement.Bound.const C).add ((fee_bound u (t J) _ _).mul (Agreement.Bound.const _)))

theorem tests (χ : Option ℕ) (J : ℕ) : ContactOrder.Test χ (Agreement.Bound J) := by
  cases χ with
  | none => exact (weak_tests 0 J).exact_case
  | some d => exact weak_tests d J

end
end Voronoi.OneBand
