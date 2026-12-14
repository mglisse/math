import Voronoi.Log.MarkCount
import Voronoi.Incidence.Affine

/-!
# A single polylogarithmic allowance for every subfamily
-/

namespace Voronoi.Log

open Finset Exponent Exponent.Count
open scoped Classical

variable {α β γ ι κ : Type} {s t r d n m k b h q : ℕ}
open Nearest Budget Rate

variable {S : Sample R3} {G : TestGraph S q} {N : R3}
variable {K H p ξ C c η δ M R : ℝ} {D j l : ℕ}

open Arbitrary

/-- All smaller generic instances are covered by the same budget.
Only the number of binary levels enters, even after fixing the input size. -/
theorem generic_cost (done : Feasible (fun _ _ => True)) :
    ∃ k : ℕ, ∀ n d : ℕ, (levels n+2)^k ≤ d → GenericCost n d := by
  obtain ⟨f,p,cost⟩ := support_cost done
  obtain ⟨m,_,count⟩ := feature_factor
  obtain ⟨k,bound⟩ := (((Poly.const 1).add p).add p).mul (Poly.const m)
  refine ⟨k,?_⟩
  intro n d budget α _ h l L g
  let a := Fintype.card α
  obtain ⟨_,c⟩ := count h L g
  rw [card_features] at c
  have lev : levels a ≤ levels n :=
    Nat.succ_le_succ (Nat.log_mono_right (Nat.pow_le_pow_left l 4))
  have b : (1+f (levels a)+f (levels a))*m ≤ d :=
    (bound (levels a)).trans ((Nat.pow_le_pow_left (Nat.add_le_add_right lev 2) k).trans budget)
  have both := Nat.add_le_add (Nat.add_le_add (le_refl (a^2))
    (exact_cost cost h L g.skew 1 le_rfl (by decide)))
    (exact_cost cost h L g.skew 2 (by decide) le_rfl)
  refine c.trans ((Nat.mul_le_mul_right _ both).trans ?_)
  calc
    (a^2 + a^2*f (levels a) + a^2*f (levels a))*m =
        (1+f (levels a)+f (levels a))*m*a^2 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ b

/-- The transfer adds one logarithm to the generic bound. Only
the final conversion to natural logarithms needs real numbers. -/
theorem combined (done : Feasible (fun _ _ => True)) :
    ∃ k : ℕ, ∀ L : Finset (AffineSubspace ℝ R3), L.Nonempty →
    (∀ i ∈ L, Module.finrank ℝ i.direction = 1) →
    (lineDiagram L).Finite ∧ (lineMemberships L).Finite ∧ (lineIncidences L).Finite ∧
      (lineDiagram L).ncard + (lineMemberships L).ncard + (lineIncidences L).ncard ≤
        L.card^2 * (levels L.card+2)^k := by
  obtain ⟨j,g⟩ := generic_cost done
  obtain ⟨K,_,t⟩ := Lines.combined_transfer
  obtain ⟨k,cost⟩ := (Poly.const K).mul
    (Poly.var.mul ((Poly.var.add (Poly.const 2)).pow j))
  refine ⟨k,?_⟩
  intro L ne h
  let G := (levels L.card+2)^j
  have one : 1 ≤ G := one_le_pow₀ (by omega)
  obtain ⟨fd,fm,fi,b⟩ := t L ne h G one (g L.card G le_rfl)
  have hn := Finset.card_pos.mpr ne
  have l : Nat.log 2 L.card + 1 ≤ levels L.card := Nat.succ_le_succ (Nat.log_mono_right
    (by simpa using Nat.pow_le_pow_right hn (by decide : 1 ≤ 4)))
  have e : K * ((Nat.log 2 L.card + 1) * G) ≤ (levels L.card+2)^k :=
    (Nat.mul_le_mul_left K (Nat.mul_le_mul_right G l)).trans (cost (levels L.card))
  refine ⟨fd,fm,fi,b.trans ?_⟩
  unfold transferCost
  exact (le_of_eq (by ring)).trans (Nat.mul_le_mul_left (L.card^2) e)

end Voronoi.Log
