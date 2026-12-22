import Mathlib.Computability.Ackermann
import Mathlib.Data.Nat.Lattice
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# The inverse of the diagonal of Mathlib's Ackermann function
-/

namespace Voronoi.Lower

open Finset
open scoped Classical
noncomputable section

variable {m n k r l : ℕ}

theorem reaches (n : ℕ) : ∃ k, n ≤ ack k k :=
  ⟨n,(Nat.le_succ n).trans ((ack_zero n).symm.le.trans (ack_le_ack (Nat.zero_le _) le_rfl))⟩

/-- The diagonal inverse used in our lower bound. Indices start at zero. -/
noncomputable def inverseAckermann (n : ℕ) : ℕ := sInf {k : ℕ | n ≤ ack k k}

theorem reached (n : ℕ) : n ≤ ack (inverseAckermann n) (inverseAckermann n) :=
  Nat.sInf_mem (s:={k : ℕ | n ≤ ack k k}) (reaches n)

theorem inverse_le (h : n ≤ ack k k) : inverseAckermann n ≤ k :=
  Nat.sInf_le (s:={j : ℕ | n ≤ ack j j}) h

theorem inverse_gt (h : ack k k < n) : k < inverseAckermann n := by
  by_contra! p
  exact h.not_ge ((reached n).trans (ack_le_ack p p))

theorem inverse_mono : Monotone inverseAckermann :=
  fun _ _ g => inverse_le (g.trans (reached _))

theorem inverse_tendsto : Filter.Tendsto inverseAckermann Filter.atTop Filter.atTop := by
  refine Filter.tendsto_atTop.2 fun k => ?_
  exact Filter.eventually_atTop.2 ⟨ack k k+1,fun _ e => (inverse_gt e).le⟩

theorem diagonal (h : 2 ≤ k) (p : n ≤ ack (k+1) k) : 2*n+1 ≤ ack (k+1) (k+1) := by
  rw [ack_succ_succ]
  refine le_trans ?_ (ack_mono_left _ h)
  dsimp only
  rw [ack_two]
  omega

end
end Voronoi.Lower
