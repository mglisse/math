import Voronoi.Rate.MarkCosts
import Voronoi.Incidence

/-!
# Rate for generic inputs and all their subfamilies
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

def ExactBound (q : ℕ) (D : ℝ) :=
  ∀ {α : Type} [Fintype α], 1 ≤ Fintype.card α →
  ∀ (L : α → Site R3), Skew L → ∀ k : ℕ, 1 ≤ k → k ≤ 2 →
    ((realized L k).card:ℝ) ≤ D*(Fintype.card α:ℝ)^((2:ℝ)+loss q)

theorem exact_rate (pd : 0 < C) (cost : PerPair q C) : ExactBound q C := by
  intro α _ n L sk k pk small
  letI : LinearOrder α := LinearOrder.lift' (Fintype.equivFin α) (Fintype.equivFin α).injective
  have p : 0 < (Fintype.card α:ℝ) := by exact_mod_cast n
  have b : ((Count.support (realized L k)).card:ℝ) ≤ (Fintype.card α:ℝ)^2 := by
    exact_mod_cast (support_bound (M:=realized L k) (fun S _ => subset_univ S)).trans_eq
      (by rw [card_univ])
  refine (cost n L sk k pk small _ (realized_family L k)).trans
    ((mul_le_mul_of_nonneg_right b (by positivity)).trans_eq ?_)
  rw [Real.rpow_add p,Real.rpow_two]
  ring

def GenericBound (q : ℕ) (D : ℝ) :=
  ∀ {α : Type} [Fintype α], 1 ≤ Fintype.card α →
  ∀ (L : α → Site R3), Generic L → (features L).Finite ∧
    ((features L).ncard:ℝ) ≤ D*(Fintype.card α:ℝ)^((2:ℝ)+loss q)

theorem generic_rate :
    ∃ C : ℕ → ℝ, Magn C ∧ ∀ q, 0 < q → 0 < C q ∧ GenericBound q (C q) := by
  obtain ⟨A,a,b⟩ := support_rate
  obtain ⟨K,k,t⟩ := powers_from_sets
  refine ⟨_,(((Magn.const 1).add a).add a).mul (Magn.const K),?_⟩
  intro q pq
  obtain ⟨p,z⟩ := b q pq
  exact ⟨by positivity,fun {_} [_] => t (loss_pos pq) (D:=A q) (exact_rate p z)⟩

end Voronoi.Rate
