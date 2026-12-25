import Voronoi.SquareBand.Index

/-!
# Charging each pair for an arbitrary finite set of bands
-/

namespace Voronoi.SquareBand

open Finset Exponent Exponent.Count Exponent.Nearest Tier Budget Orders Short Transverse ContactOrder Breadth Paths Towers
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {A B C D G H K M R c ε η δ ξ z : ℝ} {N : R3} {χ : Option ℕ}
variable {P : Angles (some d)} {R₀ : Paths.Rule}
variable {α : Type} [LinearOrder α] {F : Finset (Finset α)}
variable {r : Finset α → ℕ} {u : α × α → Finset ℝ} {a : ℝ}

theorem charge {u : α × α → Finset ℕ}
    (c : ∀ i ∈ F, ∀ e ∈ two i, r i ∈ u e)
    (test : ∀ j, (F.filter (fun i => r i = j)).card ≤
      (support (F.filter (fun i => r i = j))).card * n) :
    F.card ≤ (∑ e ∈ support F, (u e).card)*n := by
  let V := F.image r
  let W := Count.support F
  have a (j) : (F.filter (fun i => r i = j)).card ≤
      (∑ e ∈ W, if j ∈ u e then 1 else 0)*n := by
    refine (test j).trans (Nat.mul_le_mul_right _ ?_)
    rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
    apply card_le_card
    intro e m
    obtain ⟨i,mi,t⟩ := mem_biUnion.mp m
    obtain ⟨v,h⟩ := mem_filter.mp mi
    exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨i,v,t⟩,h ▸ c _ v _ t⟩
  have b := sum_le_sum (s:=V) (fun j _ => a j)
  rw [sum_card_fiberwise_eq_card_filter,filter_true_of_mem (by
    exact fun _ h => mem_image_of_mem r h),← sum_mul,sum_comm] at b
  refine b.trans (Nat.mul_le_mul_right _ (sum_le_sum (fun e _ => ?_)))
  rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
  exact card_le_card (fun _ m => (mem_filter.mp m).2)

def bands (w : Finset ℝ) := w.biUnion fun a => Icc (band a) (band a + 2)

theorem few (w : Finset ℝ) : (bands w).card ≤ w.card * 3 := by
  have t (a : ℝ) : (Icc (band a) (band a+2)).card = 3 := by
    rw [Nat.card_Icc]
    omega
  unfold bands
  refine card_biUnion_le.trans ?_
  simp only [t,sum_const,smul_eq_mul,le_refl]

end
end Voronoi.SquareBand
