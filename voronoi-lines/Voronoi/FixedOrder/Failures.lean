import Voronoi.FixedOrder.Request

/-!
# Each edge passes all its requests on most layers
-/

namespace Voronoi.FixedOrder

open Finset Fast Homogeneous Cohesion Pivots Screen
open scoped Classical
noncomputable section

variable {α β γ ι : Type} {S T E F G : Finset α} {P Q : α → α → Prop}
variable {W J I : Finset ι} {C : ι → α → α → Prop} {D : ι → α → ℕ}
variable {m n h d b k i M r : ℕ} {a : Bool} {V : Bool → α → β} {U : Bool → α → γ}
variable {e f g x y z : α} {c : α → ℕ} {j : ι}
variable {lo hi : Bool → α → α}
variable {H K R B : α → Finset ι} {l u : Bool → α → α} {t v w : ℕ}

open Extremes (Request good)

theorem failures (p : Basis V E W D P k h M)
    (u : Ready V E F W D P H (h+1)) (l : e ∈ F) (z : Budget F H ((h+1)*per t k)) :
    (W.filter (fun i => ¬works V F H D P h M e i)).card ≤ allowance h k t := by
  let T := range (h+1) ×ˢ (univ : Finset Bool)
  let bad (a : ℕ × Bool) := W.filter (fun i => ¬Request V (active F H i) P M e a.2 a.1 (D i))
  have card : (T.biUnion bad).card ≤ (h+1)*(2*k) := by
    refine card_biUnion_le.trans ((sum_le_sum (g:=fun _ => k) ?_).trans ?_)
    · intro a t
      exact one p u l (Nat.le_of_lt_succ (mem_range.mp (mem_product.mp t).1)) a.2
    · simp [T, Nat.mul_assoc]
  refine le_trans (card_le_card ?_) ((card_union_le ..).trans (Nat.add_le_add (z e l) card))
  intro i m
  obtain ⟨w,q⟩ := mem_filter.mp m
  by_contra x
  apply q
  refine ⟨fun g => x (mem_union_left _ g),?_⟩
  intro n g a
  by_contra y
  exact x (mem_union_right _ (mem_biUnion.mpr ⟨(n,a),mem_product.mpr ⟨mem_range.mpr g,
    mem_univ _⟩,mem_filter.mpr ⟨w,y⟩⟩))

end
end Voronoi.FixedOrder
