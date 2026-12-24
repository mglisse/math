import Voronoi.Tier.Final
import Voronoi.WalkTest

/-!
# Choosing the number of rounds from the size bound
-/

namespace Voronoi.Current

open Finset Tier Towers
open scoped Classical
noncomputable section

variable {d n m k h J b : ℕ} {f g x : ℕ → ℕ} {χ : Option ℕ}

def rounds (h : ℕ) := logStar h + 2

theorem allowance : Cost 0 (fun h => 2^(rounds h)) := by
  simp only [rounds,pow_add]
  exact Tier.first.mul (.const (2^2))

/-- With polynomially many layers we pay for the terminal witnesses.
With exponentially many layers we can use compression directly. -/
def method : Basis → WalkTest.Method
  | .height => .extremes
  | .exponential => .compression

def extra : Basis → ℕ
  | .height => 1
  | .exponential => 0

variable {μ : Basis}

theorem can_exp (μ : Basis) : Rate μ 1 (fun h => 2^(rounds h)) :=
  ((Tier.height μ).add (.const 2)).exp 2

theorem walk_length (μ : Basis) : Rate μ 0 (fun h => Pace.length (rounds h)) := by
  simp only [Pace.length_eq]
  exact ((Rate.const 11).mul ((Tier.height μ).add (.const 2))).add (.const 1)

theorem size (μ : Basis) : Rate μ 0 (fun h => WalkTest.size (method μ) (rounds h)) := by
  cases μ with
  | height => exact ((Rate.const 2).mul (walk_length .height)).add (.const 3)
  | exponential => exact Wages.size_cost (f:=rounds) (zero.mp allowance)

theorem layers (p : Rate μ 0 f) :
    Rate μ 0 (fun h => WalkTest.layers (method μ) (f h) (rounds h)) := by
  cases μ with
  | height => exact ((Rate.const 16).mul ((walk_length .height).add (.const 1))).mul p
  | exponential => exact Wages.layer_cost (f:=rounds) (zero.mp p) (zero.mp allowance)

theorem charge (p : Rate μ 0 f) :
    Rate μ (extra μ+1) (fun h => WalkTest.cost (method μ) (f h) (rounds h) (2^h)) := by
  cases μ with
  | height =>
    have t := (((Tier.height .height).add (.const 2)).add (.const 1)).mul
      (((Rate.const 12).mul p).add (.const 950))
    refine ((t.exp 2).exp 2).mono fun h => Extremes.cost_bound _ ?_
    rw [rounds,Towers.rise]
    exact power_le ((Towers.ceil _).trans (step _).le)
  | exponential =>
    have t := ((Tier.star.add (.const 1)).add (.const 2)).mul
      (((Rate.const 105).mul p).add (.const 811))
    exact t.bits_le fun h => Wages.at_power _ ((Towers.ceil _).trans (step _).le)

theorem expand (p : Rate μ 0 f) (q : Rate μ (d+1) g) :
    Rate μ (d+1) (fun h => Log.Cut.Overlap.expand (f h) (g h)) :=
  (((succ.mp q).add ((Rate.const 4).mul (p.lift (Nat.zero_le d)))).add (.const 25)).bits_le
    fun _ => Wages.expand_bits ..

theorem letters (a : Rate μ 0 f) (b : ℕ) :
    Rate μ (extra μ+1) (fun h => b ^ f h) :=
  (a.lift (Nat.zero_le _)).exp b

end
end Voronoi.Current
