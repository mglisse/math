import Voronoi.LocalGrid.Image

/-!
# Paying for repeated chain pairs
-/

namespace Voronoi.LocalGrid

open Finset Timeline Endpoint Rounding Log Exponent.Spatial Orders.Space Endpoint.Fork
open scoped Classical
noncomputable section

variable {α ι : Type} [LinearOrder ι]
variable {A B : α × α → Finset ι} {φ : α → ι → ι} {P : α → Finset ι}
variable {E : Type} [MetricSpace E] {S : Finset E} {p : α → ι → E}
variable {k n C D t s r L : ℕ} {K : ℝ} {x y : α} {i j l : ι}
variable {g : Grid p} {a : Bool} {e : α × α}
variable {d h b m R : ℕ} {u v w y' : Fork g A} {F G : Plot (Fork g A)}
variable {S' T : Finset (Fork g A)} {z z' : Tag α ι × Tag α ι} {c : Tag α ι}
variable {H : Finset (Tag α ι × Tag α ι)}
variable {f : Fork g A → Tag α ι × Tag α ι}
variable {U : Finset (α × α)} {q₀ j₀ : ℕ}

variable [Nonempty ι] [Fintype α] [Fintype ι]

open Recursive (cuts Settled bill watches watches_valid watches_cost ceiling packets)

def unitCost (D b j L : ℕ) :=
  (price b j + price b j*L)*((D*2+3)+(D*2+3))

theorem absorb {Y W B X : ℕ} (a : B ≤ L*W)
    (h : X ≤ (price b j₀ * Y + price b j₀ * C * B) * ((D*2+3)+(D*2+3))) :
    X ≤ unitCost D b j₀ L * (Y+C*W) := by
  rw [unitCost,mul_right_comm,add_mul]
  refine h.trans (Nat.mul_le_mul_right _ (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.le_add_right ..)) ?_))
  refine le_trans (Nat.mul_le_mul_left _ a) ?_
  rw [show price b j₀*C*(L*W) = price b j₀*L*(C*W) by ring]
  exact Nat.mul_le_mul_left _ (Nat.le_add_left ..)

theorem pairs (one : 1 ≤ K) (pack : Packing E (8*K+2) D) (cmp : Comparable p A K)
    (q : g.Due A P) (p : 2 ≤ b) (test : Test g A (D*2) b C)
    (size : g.levels.card ≤ 2^j₀) (T : Finset (Fork g A)) :
    T.card ≤ unitCost D b j₀ 2 * ((T.image (pair P)).card + C * weight P) := by
  have v := count_image (few_pairs one pack cmp q T) p
    size (g.branches_valid P) (pair_limit one pack cmp q p test T)
  rw [image_id] at v
  exact absorb (g.branches_cost P) v

end
end Voronoi.LocalGrid
