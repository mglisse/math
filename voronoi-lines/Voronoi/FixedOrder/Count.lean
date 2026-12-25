import Voronoi.FixedOrder.Failures

/-!
# Averaging across all the layers at once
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

theorem average {f : α → ι → Prop} (d : 2*m < F.card)
    (w : 2*k < W.card) (p : ∀ x ∈ F, (W.filter (fun i => ¬f x i)).card ≤ k) :
    ∃ i ∈ W, m < (F.filter fun x => f x i).card := by
  by_contra! h
  have a : ∑ i ∈ W, (F.filter fun x => f x i).card =
      ∑ x ∈ F, (W.filter (f x)).card := by
    calc
      _ = ∑ i ∈ W, ∑ x ∈ F, if f x i then 1 else 0 := by simp
      _ = _ := by rw [sum_comm]; simp
  have b : ∑ x ∈ F, W.card ≤ ∑ x ∈ F, 2*(W.filter (f x)).card := by
    refine sum_le_sum fun x u => ?_
    have r := p x u
    have t := card_filter_add_card_filter_not (s:=W) (f x)
    omega
  rw [← mul_sum,← a,sum_const,smul_eq_mul] at b
  have u := b.trans (Nat.mul_le_mul_left 2 (sum_le_sum h))
  rw [sum_const,smul_eq_mul,mul_comm W.card,← mul_assoc] at u
  exact (Nat.mul_lt_mul_of_pos_right d (by omega : 0 < W.card)).not_ge u

end
end Voronoi.FixedOrder
