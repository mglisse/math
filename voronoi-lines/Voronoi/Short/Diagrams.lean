import Voronoi.Short.Allowance
import Voronoi.Short.Power
import Voronoi.Levels.Transfer
import Voronoi.Incidence.Affine

/-!
# Features transfer at no extra cost, incidences cost one more logarithm
-/

namespace Voronoi.Short

open Finset Exponent Exponent.Count Nearest Budget Orders
open scoped Classical
noncomputable section

variable {α β γ ι κ : Type} {s t r d n m k b h q j a L : ℕ}
variable {f g l : ℕ → ℕ} {S : Sample R3} {G : TestGraph S q} {N : R3}
variable {K H p ξ C c η δ M R : ℝ} {D : ℕ}

open Arbitrary

theorem features_bound (done : Feasible (χ:=none) a (fun _ _ => True)) {ε : ℝ} (pos : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : Finset (AffineSubspace ℝ R3), L.Nonempty →
    (∀ i ∈ L, Module.finrank ℝ i.direction = 1) →
    (lineDiagram L).Finite ∧ ((lineDiagram L).ncard:ℝ) ≤
      C * (L.card:ℝ)^2 * (1+Real.log (L.card:ℝ))^((a:ℝ)+ε) := by
  obtain ⟨j,pj,u⟩ := choose_power pos
  obtain ⟨B,pB,g⟩ := generic_cost done pj
  obtain ⟨k,p,t⟩ := Levels.transfer
  refine ⟨_,price_pos (Nat.mul_pos p pB) a ε,?_⟩
  intro L ne dim
  choose F eq using fun i : L => Lines.realization (dim i.val i.property)
  have h : 1 ≤ Fintype.card ↥L := by simpa using card_pos.mpr ne
  have bound (s : ℕ) (ps : 1 ≤ s) (l : levels L.card ≤ s^j) :
      (features F).Finite ∧ (features F).ncard ≤ k*B*s*(levels L.card)^a*L.card^2 := by
    have low : levels (Fintype.card ↥L) ≤ s^j := by simpa using l
    obtain ⟨fd,bd⟩ := t h _ (allowance_pos pB ps a _) (g _ s ps low) F
    rw [Fintype.card_coe] at bd
    exact ⟨fd,bd.trans_eq (by ring)⟩
  constructor
  · rw [Lines.diagram_eq eq]
    obtain ⟨s,ps,l,_⟩ := cover_power pos u (levels_pos L.card)
    exact (bound s ps l).1.image _
  · rw [Lines.diagram_card eq]
    exact convert (card_pos.mpr ne) pos u (fun s ps l => (bound s ps l).2)

theorem combined_bound (done : Feasible (χ:=none) a (fun _ _ => True)) {ε : ℝ} (pos : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : Finset (AffineSubspace ℝ R3), L.Nonempty →
    (∀ i ∈ L, Module.finrank ℝ i.direction = 1) →
    (lineDiagram L).Finite ∧ (lineMemberships L).Finite ∧ (lineIncidences L).Finite ∧
      ((lineDiagram L).ncard : ℝ) + (lineMemberships L).ncard + (lineIncidences L).ncard ≤
        C * (L.card:ℝ)^2 * (1+Real.log (L.card:ℝ))^(((a+1:ℕ):ℝ)+ε) := by
  obtain ⟨j,pj,u⟩ := choose_power pos
  obtain ⟨B,pB,g⟩ := generic_cost done pj
  obtain ⟨k,p,t⟩ := Lines.combined_transfer
  refine ⟨_,price_pos (Nat.mul_pos p pB) (a+1) ε,?_⟩
  intro L ne dim
  have h := card_pos.mpr ne
  have bound (s : ℕ) (ps : 1 ≤ s) (l : levels L.card ≤ s^j) :=
    t L ne dim _ (allowance_pos pB ps a _) (g _ s ps l)
  obtain ⟨s,ps,l,_⟩ := cover_power pos u (levels_pos L.card)
  obtain ⟨fd,fm,fi,_⟩ := bound s ps l
  refine ⟨fd,fm,fi,?_⟩
  rw [← Nat.cast_add,← Nat.cast_add]
  apply convert h pos u
  intro s ps l
  have b : Nat.log 2 L.card + 1 ≤ levels L.card := Nat.succ_le_succ (Nat.log_mono_right
    (by simpa using Nat.pow_le_pow_right h (by decide : 1 ≤ 4)))
  refine (bound s ps l).2.2.2.trans ?_
  unfold transferCost
  exact (Nat.mul_le_mul_left k (Nat.mul_le_mul_right _ b)).trans_eq (by ring)

end
end Voronoi.Short
