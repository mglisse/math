import Voronoi.Rate.GenericCosts

/-!
# A uniform bound on features, memberships and contacts for all inputs
-/

namespace Voronoi.Rate

open RealAlgebra Polynomial Finset Filter Set
open scoped Classical Topology

variable {I J R S : Type*} [CommRing R] [CommRing S]
variable {A B : Type 1} {W : Type} [TopologicalSpace W]
variable {n m k : ℕ} {a b c d t x y z : ℝ}


open Exponent Exponent.Nearest Exponent.Count
open scoped Classical

variable {q l b j : ℕ} {S : Sample R3} {G : TestGraph S q} {N : R3}
variable {K H p ξ C η δ M R : ℝ} {D : ℕ → ℕ}

open Arbitrary

theorem level_rate (pq : 0 < q) (h : 1 ≤ n) :
    (Budget.levels n:ℝ) ≤ (1+4/Real.log 2)*logFactor (loss q) 1 * (n:ℝ)^loss q := by
  obtain ⟨_,g⟩ := log_factor (loss_pos pq) 1
  have l := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have a := g n (by exact_mod_cast h)
  rw [pow_one] at a
  rw [mul_assoc]
  exact (Budget.levels_bound h).trans (mul_le_mul_of_nonneg_left a (by positivity))

theorem family_rate :
    ∃ C : ℕ → ℝ, Magn C ∧ ∀ q, 0 < q →
    ∀ L : Finset (AffineSubspace ℝ R3), L.Nonempty →
    (∀ i ∈ L, Module.finrank ℝ i.direction = 1) →
    (lineDiagram L).Finite ∧ (lineMemberships L).Finite ∧ (lineIncidences L).Finite ∧
      ((lineDiagram L).ncard : ℝ) + (lineMemberships L).ncard + (lineIncidences L).ncard ≤
        (L.card:ℝ)^2 * (C q * (L.card:ℝ)^(36/(q:ℝ))) := by
  obtain ⟨K,_,t⟩ := Lines.combined_transfer
  obtain ⟨A,a,g⟩ := generic_rate
  have B := (Magn.const (1+4/Real.log 2)).mul (loss_reciprocal.logFactor (Poly.const 1))
  refine ⟨_,(Magn.const K).mul (B.mul (a.add (Magn.const 1))),?_⟩
  intro q pq L ne h
  obtain ⟨ap,v⟩ := g q pq
  have hn := Finset.card_pos.mpr ne
  obtain ⟨G,one,generic,r⟩ := budget_product (loss_pos pq) ap hn
    (generic_costs (loss_pos pq) ap v L.card) (level_rate pq hn)
  obtain ⟨fd,fm,fi,b⟩ := t L ne h G one generic
  have n : 0 < (L.card:ℝ) := by exact_mod_cast hn
  refine ⟨fd,fm,fi,?_⟩
  calc
    _ ≤ (K:ℝ)*(transferCost L.card G:ℝ) := by exact_mod_cast b
    _ ≤ _ := (mul_le_mul_of_nonneg_left r (Nat.cast_nonneg K)).trans_eq (by
      rw [Real.rpow_add n,Real.rpow_two,show loss q + loss q = 36/(q:ℝ) by unfold loss; ring]
      ring)

end Voronoi.Rate
