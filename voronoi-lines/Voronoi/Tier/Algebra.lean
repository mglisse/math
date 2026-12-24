import Voronoi.Tier.Basic

/-!
# Closure at any fixed number of exponentials
-/

namespace Voronoi.Tier

open Finset Towers Ledger
open scoped Classical
noncomputable section

variable {a b k n d i j m r s h t : ℕ} {f g x y z : ℕ → ℕ}
open Repetition (bits bits_large)
open Agreement (steps)
variable {μ : Basis}

namespace Rate

theorem add (a : Rate μ d f) (b : Rate μ d g) : Rate μ d (fun h => f h+g h) := by
  induction d generalizing f g with
  | zero => exact Poly.add a b
  | succ d ih =>
    rw [succ] at a b ⊢
    exact (ih a b).mono fun _ => bit_add ..

theorem mul (a : Rate μ d f) (b : Rate μ d g) : Rate μ d (fun h => f h*g h) := by
  cases d with
  | zero => exact Poly.mul a b
  | succ d =>
    rw [succ] at a b ⊢
    exact (a.add b).mono fun _ => bit_mul ..

theorem pow (a : Rate μ d f) (k : ℕ) : Rate μ d (fun h => f h^k) := by
  induction k with
  | zero => simp only [pow_zero]; exact const 1
  | succ k ih => simp only [pow_succ]; exact ih.mul a

theorem bit (a : Rate μ d f) : Rate μ d (fun h => bits (f h)) :=
  (a.add (const 1)).mono fun _ => bit_small _

theorem rise (a : Rate μ d f) : Rate μ (d+1) f := succ.mpr a.bit

theorem lift (a : Rate μ d f) (t : d ≤ j) : Rate μ j f := by
  induction j,t using Nat.le_induction with
  | base => exact a
  | succ _ _ ih => exact ih.rise

theorem maximum (a : Rate μ d f) (b : Rate μ d g) : Rate μ d (fun h => max (f h) (g h)) :=
  (a.add b).mono fun _ => max_le (Nat.le_add_right ..) (Nat.le_add_left ..)

end Rate

end
end Voronoi.Tier
