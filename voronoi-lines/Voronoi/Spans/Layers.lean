import Voronoi.Spans.Bound

/-!
# Counting disjoint records of the same subset by their multiplicity
-/

namespace Voronoi.Spans

open Finset Exponent Exponent.Count Rounding
open scoped Classical
noncomputable section

variable {α ι β : Type} [Fintype α] [LinearOrder α] [Fintype ι] [LinearOrder ι]
variable {a : ι → ι} {g : ι → Finset α} {i j t u : ι}
variable {S T : Finset α} {x y : α} {e : α × α} {U V : Finset ι}
variable {B : α × α → Finset ι} {C D K L n m b h k : ℕ}

theorem slice_sum {γ : Type} (V : Finset γ) (w : γ → ℕ)
    (b : ∀ i ∈ V, w i ≤ n) :
    ∑ t ∈ range n, (V.filter (fun i => t < w i)).card = ∑ i ∈ V, w i := by
  simp_rw [card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  have eq : (range n).filter (fun t => t < w i) = range (w i) := by
    ext t
    rw [mem_filter,mem_range,mem_range]
    exact and_iff_right_of_imp fun h => h.trans_le (b _ hi)
  rw [← card_filter,eq,card_range]

/-- Every subset is charged at all levels below its multiplicity.
Each of its pairs is available at those same levels. -/
theorem weighted (V : Finset (Finset α)) (w : Finset α → ℕ) (u : α × α → ℕ)
    (h : ∀ W ⊆ V, W.card ≤ (support W).card * K)
    (cost : ∀ i ∈ V, ∀ e ∈ two i, w i ≤ u e) :
    ∑ i ∈ V, w i ≤ (∑ e, u e)*K := by
  let m := max (V.sup w) (univ.sup u)
  rw [← slice_sum V w (n:=m) (fun _ q => (le_sup q).trans (le_max_left _ _)),
    ← slice_sum univ u (n:=m) (fun _ q => (le_sup q).trans (le_max_right _ _)),sum_mul]
  refine sum_le_sum fun t _ => (h _ (filter_subset _ V)).trans (Nat.mul_le_mul_right _ ?_)
  apply card_le_card
  intro e he
  obtain ⟨i,hi,mi⟩ := mem_biUnion.mp he
  obtain ⟨q,r⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨mem_univ _,r.trans_le (cost i q e mi)⟩

omit [Fintype ι] in
theorem Apart.pay (z : Apart a U) (s : ∀ i ∈ U, Meets a V i) : U.card ≤ V.card := by
  choose d m l r using s
  refine (card_le_card_of_injOn (fun i => if h : i ∈ U then some (d i h) else none)
    (t:=V.image some) ?_ ?_).trans card_image_le
  · intro i hi
    simp only [dif_pos (show i ∈ U from hi)]
    exact mem_image_of_mem _ (m i hi)
  · intro i hi j hj e
    simp only [dif_pos (show i ∈ U from hi),dif_pos (show j ∈ U from hj),Option.some.injEq] at e
    rcases lt_trichotomy i j with u|u|u
    · exact ((z hi hj u).not_ge ((l j hj).trans (e.symm.trans_le (r i hi)))).elim
    · exact u
    exact ((z hj hi u).not_ge ((l i hi).trans (e.trans_le (r j hj)))).elim

end
end Voronoi.Spans
