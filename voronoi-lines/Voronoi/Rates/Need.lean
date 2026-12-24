import Voronoi.Rates.Pad

/-!
# Charging for the length of the alternating lists
-/

namespace Voronoi.Rates

open Finset Tier Towers Ledger
open scoped Classical
noncomputable section

variable {μ : Basis}
variable {a b d k n m i j r h : ℕ} {f g x y z : ℕ → ℕ}
open Agreement (steps)
open Current (rounds)

theorem power (r : ℕ) : Agreement.power r + 1 = 2*2^r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Agreement.power,pow_succ,←mul_assoc,←ih]
    omega

theorem power_cost (e : Rate μ d (fun h => 2^(rounds h))) : Rate μ d (fun h => Agreement.power (rounds h)) :=
  ((Rate.const 2).mul e).mono fun _ => (Nat.le_succ _).trans (power _).le

theorem length_cost (e : Rate μ d (fun h => 2^(rounds h))) : Rate μ d (fun h => Agreement.length (rounds h)+1) :=
  ((Rate.const 6).mul e).mono fun h => by
    have := CompactCuts.length_exact (rounds h)
    omega

theorem need (e : Rate μ d (fun h => 2^(rounds h))) (a : Rate μ d f) :
    Rate μ d (fun h => Agreement.need (rounds h) (f h)) :=
  (length_cost e).mul a

end
end Voronoi.Rates
