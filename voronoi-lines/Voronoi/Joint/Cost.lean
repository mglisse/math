import Voronoi.Joint.Charges

/-!
# Selection cost at arbitrary logarithmic depth
-/

namespace Voronoi.Joint

open Finset Timeline Endpoint Log Exponent.Spatial Orders.Space
open scoped Classical
noncomputable section

variable {α β γ ι κ : Type} {s t l k m n b C D L r h : ℕ}
variable {u : ι → ℕ} {i j w : ι}

open Agreement

def price (b r h C : ℕ) := payment b r (2*h+2) * (1+2*C)

theorem price_bound (b : ℕ) {c : ℕ → ℕ} (a : Bound r c) :
    Bound r (fun h => price b r h (c h)) :=
  ((payment_bound b r).input (((Bound.const 2).mul Bound.var).add (Bound.const 2))).mul
    ((Bound.const 1).add ((Bound.const 2).mul a))

namespace Family

variable {f : Family u α β} {d : α → Bool} {v : γ → α} {name : γ × γ → β}
variable {U : Finset (γ × γ)}
variable {A : β → Finset ι} {P : α → Finset ι} {e : γ × γ}
variable [Fintype ι] [LinearOrder ι]

variable [Fintype α] [Fintype β]

def Priced (f : Family u α β) (n : ℕ) :=
  ∀ d A P, f.Select d A P → weight A ≤ n * (Fintype.card β + weight P)

theorem Test.priced [Nonempty ι] (test : f.Test b copies C)
    (verts : Fintype.card α ≤ 2^h) (rows : Fintype.card β ≤ 2^h)
    (card : Fintype.card ι ≤ 2^h) (r : ℕ) : f.Priced (price b r h C) := by
  intro d A P s
  apply (selection s test verts rows card r).trans
  rw [price,mul_assoc]
  apply Nat.mul_le_mul_left
  rw [add_mul,one_mul,mul_add,← mul_assoc C 2,mul_comm C 2]
  omega

end Family

end
end Voronoi.Joint
