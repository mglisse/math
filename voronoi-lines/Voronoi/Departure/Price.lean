import Voronoi.Departure.Arbitrary
import Voronoi.Repetition.Logarithms

/-!
# One double logarithm, with exponent one
-/

namespace Voronoi.Departure

open Finset Exponent Axial Reach
open scoped Classical
noncomputable section

variable {ι : Type} {a b c d i j l : ι} {V : Finset ι} {E : Finset (ι × ι)}
variable {f : Frame R3} {L : ι → Site R3} {Z : ι → R3} {G F : ι → ι → Prop}
variable {n m q k p : ℕ} {l₀ z₀ : Fin n → ℝ} {e : Fin m ↪o Fin n}
variable {s t x r w A H K ε δ : ℝ} {X Y O Q N : R3}

open Nearest Height Book
variable {B : Book ι n} {u : Fin n} {U : ι → ι → ℝ}
variable {x₀ y₀ D θ β y : ℝ} {S : ι → Site R3}
variable {C : Gauge}

open Filter
open scoped Topology

def Net.coeff (A : Net C) :=
  A.m ^ A.steps * (4*spanCost*((Spatial.packing R3 8).choose*2+1)) * 300 + 1

theorem postprice_le {n m : ℕ} (size : m ≤ n^4) :
    Postorder.cost m + 1 ≤ 300 * (Nat.log 2 (Budget.levels n)+2) := by
  have a := Nat.log_mono_right (b:=2) size
  have b : Nat.log 2 m + 2 ≤ Budget.levels n*2 := by unfold Budget.levels; omega
  have v := Nat.log_mono_right (b:=2) b
  rw [Nat.log_mul_base (by decide) (Nat.ne_of_gt (Budget.levels_pos n))] at v
  unfold Postorder.cost Postorder.factor
  omega

theorem postprice (n : ℕ) :
    Postorder.cost n + 1 ≤ 300 * (Nat.log 2 (Budget.levels n)+2) :=
  postprice_le (Nat.le_self_pow (by decide : 4 ≠ 0) _)

theorem Net.price_le (A : Net C) {n m : ℕ} (size : m ≤ n^4) :
    A.cost m ≤ A.coeff * (Nat.log 2 (Budget.levels n)+2) := by
  let d := A.m ^ A.steps * (4*spanCost*((Spatial.packing R3 8).choose*2+1))
  have a : A.cost m = d*(Postorder.cost m+1) := by
    unfold Net.cost frameCost density Postorder.density d
    ring
  rw [a]
  exact (Nat.mul_le_mul_left d (postprice_le size)).trans (by
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.le_succ _))

theorem Net.price (A : Net C) (n : ℕ) :
    A.cost n ≤ A.coeff * (Nat.log 2 (Budget.levels n)+2) :=
  A.price_le (Nat.le_self_pow (by decide : 4 ≠ 0) _)

theorem Net.bound (A : Net C) (pos : 1 ≤ n) (le : k ≤ A.cost n * m) :
    (k:ℝ) ≤ Repetition.constant A.coeff 0 1 * m * (1+Real.log (1+Real.log (n:ℝ))) := by
  have h : k ≤ A.coeff * (((Nat.log 2 (Budget.levels n)+2)^1 * (Budget.levels n)^0) * m) := by
    rw [pow_one,pow_zero,mul_one,← mul_assoc]
    exact le.trans (Nat.mul_le_mul_right _ (A.price n))
  simpa only [pow_zero,mul_one,pow_one] using Repetition.convert_count pos h

end
end Voronoi.Departure
