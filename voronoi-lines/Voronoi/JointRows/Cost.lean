import Voronoi.JointRows.Charges
import Voronoi.Joint.Cost

/-!
# The selection bound with only local order
-/

namespace Voronoi.JointRows

open Finset Timeline Endpoint Log Exponent.Spatial Orders.Space Joint Exponent.Count
open scoped Classical
noncomputable section

variable {α β γ ι κ : Type} {s t l k m n b C D L r h : ℕ}
variable {u : ι → ℕ} {i j w : ι}

open Joint.Family

open Towers Tier Ledger

def depth (h : ℕ) := logStar (3*(2*h+2))

def price (b r h C : ℕ) := payment b r (2*h+2) * (1+2*C)

theorem price_rate {μ : Basis} {x y c : ℕ → ℕ} (a : Rate μ 0 y)
    (s : Room x) (g : Rate μ 1 c) :
    Rate μ 1 (fun h => price (y h) (depth (x h)) (x h) (c h)) :=
  (LocalCosts.factor (.const _) (Tier.required (.const _) (a.add (.const 1)))
    ((Room.const 3).mul (((Room.const 2).mul s).add (.const 2)))).mul
      ((Rate.const 1).add ((Rate.const 2).mul g))

variable {f : Family u α β} {d : α → Bool} {v : γ → α} {name : γ × γ → β}
variable {U : Finset (γ × γ)}
variable {A : β → Finset ι} {P : α → Finset ι} {e : γ × γ}
variable [Fintype ι] [LinearOrder ι]

variable [Fintype α] [Fintype β]

theorem Test.priced [Nonempty ι] (test : Test f b copies C)
    (verts : Fintype.card α ≤ 2^h) (rows : Fintype.card β ≤ 2^h)
    (card : Fintype.card ι ≤ 2^h) (r : ℕ) : f.Priced (price b r h C) := by
  intro d A P s
  apply (selection s test verts rows card r).trans
  rw [price,mul_assoc]
  apply Nat.mul_le_mul_left
  rw [add_mul,one_mul,mul_add,← mul_assoc C 2,mul_comm C 2]
  omega

end
end Voronoi.JointRows
