import Voronoi.PlaneCopies.Fees

/-!
# Local slabs on indexed copies with repeated physical pairs
-/

namespace Voronoi.PlaneCopies

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies Compression Exposure.Flow Towers
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E H : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G c η : ℝ} {i j : Fin n} {r s : Fin (S.k+2)}
variable {T : Table S Z n} {U N : R3} {t : Fin b ↪o Fin n}

/-- The order on the contacts only has to hold along short walks.
Multiplicities of the same physical pair are allowed, with no bound
on their total across different vertices. -/
theorem graph (d : ℕ) :
    ∃ C : ℕ, ∀ {S : Sample R3 (some d)} {Z β : Type} [Fintype Z]
      {E : Finset Z} {V : Bool → Z → β} {n L h : ℕ} {K : ℝ} {T : Table S Z n}
      {U : R3}, Sized S Z h → Valid T V E L K → ‖U‖ = 1 →
      (logStar h+2)^C ≤ n → Separated T V E U (distance h) →
      ThinAt V E ((L+1)^2 * 2^((logStar h+2)^C)) := by
  obtain ⟨m,paths⟩ := LinearSlice.finite_paths
  obtain ⟨C,c⟩ := MovingPairs.together (count_rate .height d m) (price_rate .height d m)
  refine ⟨C,?_⟩
  intro S Z β _ E V n L h K T U size p unit many sep
  exact Log.Cut.Overlap.Thin.mono (slabs (seen p) unit paths ((c h).1.trans many) size.bound sep)
    (Nat.mul_le_mul_left _ (c h).2)

end
end Voronoi.PlaneCopies
