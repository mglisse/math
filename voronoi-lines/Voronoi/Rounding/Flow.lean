import Voronoi.Rounding.Mixture

/-!
# Fractional adjacencies and cumulative starting mass
-/

namespace Voronoi.Rounding

open Finset Timeline
open scoped Classical
noncomputable section

variable {α ι : Type} [Fintype α] [Fintype ι] [LinearOrder ι]
variable {A B : α × α → Finset ι} {P : α → Finset ι}
variable {φ : α → ι → ι}
variable {p : ι → ℝ} {w : α → ι → ℝ} {a b k n C D K : ℕ}

/-- Only the bounds on total storage, degree and increases are needed
for the rounding step. -/
structure Flow (B : α × α → Finset ι) (C D : ℕ) (φ : α → ι → ι := fun _ => id) where
  live : α → α → ι → ℝ
  starts : α → α → ι → ℝ
  amount : α → α → ℝ
  budget : (∑ x, ∑ y, amount x y) ≤ C
  degree : ∀ x t, (∑ y, live x y t) ≤ D
  nonneg : ∀ x y t, 0 ≤ live x y t
  enough : ∀ x y t, t ∈ B (x,y) → 1 ≤ live x y (φ x t) + live y x (φ y t)
  begun : ∀ x y t, live x y t ≤ starts x y t
  capped : ∀ x y t, starts x y t ≤ amount x y
  positive : ∀ x y, 0 ≤ amount x y
  increasing : ∀ x y, Monotone (starts x y)
  rise : ∀ x y, ∀ {s t}, s ≤ t → live x y t + starts x y s ≤ live x y s + starts x y t

theorem flow_at (h : LocalBudget φ B n K) (l : SmallAt φ B) (pn : 0 < n) :
    Nonempty (Flow B (4 * n) (scale K) φ) := by
  obtain ⟨q,m,w,d⟩ := mixture h l pn
  let L := fun x y t => ∑ J, q J * J.live x y t
  let R := fun x y t => ∑ J, q J * J.starts x y t
  let W := fun x y => ∑ J, q J * (J.tickets x y).card
  refine ⟨L,R,W,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · have eq : ∑ x, ∑ y, W x y = ∑ J, q J * J.total := by
      simp only [W,Plan.total,Nat.cast_sum,mul_sum]
      rw [sum_comm (s:=univ (α:=Plan φ B))]
      exact sum_congr rfl fun _ _ => sum_comm
    rw [eq,Nat.cast_mul,Nat.cast_ofNat]
    exact w
  · intro x t
    unfold L
    rw [sum_comm]
    simpa only [Plan.degree,mul_sum] using d x t
  · exact fun x y t => sum_nonneg fun J _ => mul_nonneg (m.1 _) (J.live_nonneg _ _ _)
  · intro x y t a
    unfold L
    rw [← sum_add_distrib,← m.2]
    refine sum_le_sum fun J _ => ?_
    rw [← mul_add]
    exact le_mul_of_one_le_right (m.1 _) (J.demand a)
  · exact fun x y t => sum_le_sum fun J _ => mul_le_mul_of_nonneg_left (J.started _ _ _) (m.1 _)
  · intro x y t
    refine sum_le_sum fun J _ => mul_le_mul_of_nonneg_left ?_ (m.1 _)
    exact Nat.cast_le.mpr (card_filter_le _ _)
  · exact fun _ _ => sum_nonneg fun J _ => mul_nonneg (m.1 _) (by positivity)
  · intro x y s t a
    exact sum_le_sum fun J _ => mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (J.starts_mono _ _ a)) (m.1 _)
  · intro x y s t a
    unfold L R
    rw [← sum_add_distrib,← sum_add_distrib]
    refine sum_le_sum fun J _ => ?_
    rw [← mul_add,← mul_add]
    exact mul_le_mul_of_nonneg_left (J.rise _ _ a) (m.1 _)

theorem flow (h : Budget B n K) (l : Small B) (pn : 0 < n) :
    Nonempty (Flow B (4 * n) (scale K)) := flow_at h.at_id l.at_id pn

end
end Voronoi.Rounding
