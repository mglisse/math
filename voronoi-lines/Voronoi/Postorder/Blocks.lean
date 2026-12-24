import Voronoi.Postorder.Inside

/-!
# Passing from short lists to long lists
-/

namespace Voronoi.Postorder

open Finset Timeline
open scoped Classical
noncomputable section

variable {α ι : Type} [LinearOrder ι]
variable {V : Finset α} {T : Finset ι} {U : Finset ℕ}
variable {r : α → ℕ} {S : α → Finset ι} {z : ι → ℕ}
variable {x y : α} {i j k l t : ι} {a b d m n h u v : ℕ}

def Estimate (r : α → ℕ) (ι : Type) [LinearOrder ι] (m C : ℕ) : Prop :=
  ∀ ⦃V : Finset α⦄ ⦃S : α → Finset ι⦄ ⦃T⦄, Avoid V r S → OnTimes V S T → T.card ≤ m →
    ∑ x ∈ V, (S x).card ≤ C*(V.card + m)

variable {C : ℕ}

theorem Estimate.final_blocks (ih : Estimate r ι m C) (av : Avoid V r S)
    (sub : OnTimes V S T) (p : Blocks T (range n) z) (pos : 0 < n)
    (cap : ∀ j ∈ range n, (part z j T).card ≤ m) :
    ∑ x ∈ V, (part z (lastBlock z S x) (S x)).card ≤ C*(V.card + m*n) := by
  let W := fun j => V.filter (lastBlock z S · = j)
  let f := fun x => (part z (lastBlock z S x) (S x)).card
  have within (j) (mj : j ∈ range n) :
      ∑ x ∈ W j, f x ≤ C*((W j).card + m) := by
    have e : ∑ x ∈ W j, f x = ∑ x ∈ W j, (withinBlock z j S x).card := by
      refine sum_congr rfl fun x a => ?_
      dsimp only [f,withinBlock]
      rw [(mem_filter.mp a).2]
    rw [e]
    exact ih (av.localize (W j) (filter_subset _ _) _ (fun x _ => part_sub z j (S x)))
      (fun x a => part_mono z j (sub (mem_filter.mp a).1)) (cap j mj)
  have covers (x) (a : x ∈ V) : lastBlock z S x ∈ range n :=
    mem_range.mpr (last_lt p pos (sub a))
  have total : ∑ j ∈ range n, (W j).card = V.card :=
    (card_eq_sum_card_fiberwise (f:=lastBlock z S) (s:=V) (t:=range n) covers).symm
  calc
    _ = ∑ j ∈ range n, ∑ x ∈ W j, f x := (sum_fiberwise_of_maps_to covers f).symm
    _ ≤ ∑ j ∈ range n, C*((W j).card + m) := sum_le_sum within
    _ = _ := by rw [← mul_sum,sum_add_distrib,total,sum_const,smul_eq_mul,card_range,mul_comm n]

theorem Estimate.extend (ih : Estimate r ι m C) (mp : 0 < m) (np : 0 < n)
    (cap : n^5 ≤ m*n) : Estimate r ι (m*n) (C+4) := by
  intro V S T av sub size
  obtain ⟨z,p,h⟩ := partition size mp
  calc
    _ ≤ ∑ x ∈ V, ((part z (lastBlock z S x) (S x)).card +
        (early z S x).card + (contract z S x).card) := sum_le_sum fun x _ => token_cost z S x
    _ ≤ C*(V.card+m*n) + T.card + (4*V.card+(range n).card^5) := by
      rw [sum_add_distrib,sum_add_distrib]
      exact Nat.add_le_add (Nat.add_le_add (ih.final_blocks av sub p np h)
        (av.early_count sub p)) (av.blocks sub p)
    _ ≤ _ := by rw [card_range,add_mul]; omega

end
end Voronoi.Postorder
