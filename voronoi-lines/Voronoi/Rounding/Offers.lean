import Voronoi.Rounding.Bills

/-!
# An inexpensive interval cover for any specified weights
-/

namespace Voronoi.Rounding

open Finset Timeline
open scoped Classical
noncomputable section

variable {α ι : Type} [Fintype α] [Fintype ι] [LinearOrder ι]
variable {A B : α × α → Finset ι} {P : α → Finset ι}
variable {φ : α → ι → ι}
variable {p : ι → ℝ} {w : α → ι → ℝ} {a b k n C D K : ℕ}

/-- Number of selected occurrences in terms of the available space n
and the number of price events. -/
def Budget (B : α × α → Finset ι) (n K : ℕ) : Prop :=
  ∀ ⦃A : α × α → Finset ι⦄ ⦃P : α → Finset ι⦄,
    (∀ e, A e ⊆ B e) → Charged univ A P → mass univ A ≤ n + K * weight P

def LocalBudget (φ : α → ι → ι) (B : α × α → Finset ι) (n K : ℕ) : Prop :=
  ∀ ⦃A : α × α → Finset ι⦄ ⦃P : α → Finset ι⦄,
    (∀ e, A e ⊆ B e) → LocalCharge φ A P → mass univ A ≤ n + K * weight P

omit [Fintype ι] in
theorem Budget.at_id (h : Budget B n K) : LocalBudget (fun _ => id) B n K := by
  intro A P a c
  exact h a (fun e _ => by simpa only [image_id] using c e)

def scale (K : ℕ) := 4*K+4

theorem offer (h : LocalBudget φ B n K) (l : SmallAt φ B) (pos : ∀ x t, 0 ≤ w x t) :
    ∃ J : Plan φ B, (J.total : ℝ) + bill w J ≤ 4*n + (scale K : ℝ) * weightOf w := by
  let P := fun x => events (w x)
  obtain ⟨A,a,c,g⟩ := select φ B P
  let J : Plan φ B := ⟨(A,P),g⟩
  have v : (weight P : ℝ) ≤ weightOf w := by
    simp only [weight,Nat.cast_sum]
    exact sum_le_sum fun x _ => events_size (pos x)
  have f : (J.total : ℝ) ≤ 2 * (n + (K:ℝ) * weightOf w) := by
    have r : J.total ≤ 2 * (n + K * weight P) :=
      J.total_le.trans (Nat.mul_le_mul_left 2 (h a c))
    exact (show (J.total : ℝ) ≤ 2 * (n + (K:ℝ) * (weight P : ℝ)) by exact_mod_cast r).trans
      (mul_le_mul_of_nonneg_left (add_le_add_right (mul_le_mul_of_nonneg_left v (by positivity)) _) (by positivity))
  refine ⟨J,?_⟩
  have v' := bill_le J a l pos rfl
  simp only [scale,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat]
  linarith only [f,v', Nat.cast_nonneg (α:=ℝ) n]

theorem singletons (B : α × α → Finset ι) (l : SmallAt φ B) :
    ∃ J : Plan φ B, ∀ x t, J.degree x t ≤ 4 := by
  have g : Covers φ B B (fun _ => univ) := fun _ t h => ⟨t,h,.inl (center _ _)⟩
  let J : Plan φ B := ⟨(B,fun _ => univ),g⟩
  refine ⟨J,fun x t => ?_⟩
  calc
    _ ≤ ∑ y, if y ∈ atTime φ B x t then (1:ℝ) else 0 := by
      refine sum_le_sum fun y _ => ?_
      unfold Plan.live
      split
      next h =>
        obtain ⟨i,m,v⟩ := h
        have eq : i = t := at_price (mem_univ _) v
        have inC : y ∈ atTime φ B x t :=
          mem_filter.mpr ⟨mem_univ _,eq ▸ m⟩
        rw [if_pos inC]
      next => split <;> norm_num
    _ = ((atTime φ B x t).card : ℝ) := by rw [← sum_filter]; simp
    _ ≤ _ := by exact_mod_cast l x t

theorem scaled_bill (r : ℝ) (J : Plan φ B) (w : α → ι → ℝ) :
    bill (fun x t => r * w x t) J = r * bill w J := by
  simp only [bill,mul_sum,mul_assoc]

omit [LinearOrder ι] in
theorem scaled_weight (r : ℝ) (w : α → ι → ℝ) :
    weightOf (fun x t => r * w x t) = r * weightOf w := by
  simp only [weightOf,mul_sum]

theorem price_test (h : LocalBudget φ B n K) (l : SmallAt φ B) (pos : ∀ x t, 0 ≤ w x t)
    {r : ℝ} (p : 0 ≤ r) :
    ∃ J : Plan φ B, r * J.total + bill w J ≤ r * (4*n) + (scale K : ℝ) * weightOf w := by
  rcases p.eq_or_lt with e|e
  · obtain ⟨J,g⟩ := singletons B l
    refine ⟨J,?_⟩
    rw [← e,zero_mul,zero_add,zero_mul,zero_add]
    simp only [bill, weightOf, mul_sum]
    refine sum_le_sum fun x _ => sum_le_sum fun t _ => ?_
    rw [mul_comm (scale K : ℝ)]
    have b : (4:ℝ) ≤ scale K := by simp [scale]
    exact mul_le_mul_of_nonneg_left ((g _ _).trans b) (pos _ _)
  obtain ⟨J,hJ⟩ := offer h l (w:=fun x t => r⁻¹ * w x t)
    (fun x t => mul_nonneg (by positivity) (pos x t))
  rw [scaled_weight,scaled_bill] at hJ
  refine ⟨J,?_⟩
  have b := mul_le_mul_of_nonneg_left hJ p
  rw [mul_add,← mul_assoc r,mul_inv_cancel₀ e.ne',one_mul,
    mul_add,mul_left_comm r (scale K : ℝ),← mul_assoc r r⁻¹,mul_inv_cancel₀ e.ne',one_mul] at b
  exact b

end
end Voronoi.Rounding
