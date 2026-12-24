import Voronoi.Recursive.Full
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Repetition at any fixed logarithmic depth
-/

namespace Voronoi.Recursive

open Finset Timeline Endpoint Log Exponent.Spatial Orders.Space
open scoped Classical
noncomputable section

variable {α ι : Type} [LinearOrder ι]
variable {A B : α × α → Finset ι} {P : α → Finset ι}
variable {k n C D t s r L d h b m R : ℕ} {x y : α} {i j l : ι}
variable {a : Bool} {e : α × α} {U : Finset (α × α)}
variable {z z' : Tag α ι × Tag α ι} {c : Tag α ι}
variable {H : Finset (Tag α ι × Tag α ι)}
variable {E : Type} [MetricSpace E] {p : α → ι → E} {g : Grid p}
variable {K : ℝ} {M : Finset ℕ} {u j₀ : ℕ}

open Agreement

open Filter

theorem starting (b : ℕ) : Bound 0 (Short.price b) := by
  obtain ⟨C,_,s⟩ := Timeline.estimate b 1 le_rfl
  refine ((Bound.const C).mul (Bound.var.add (Bound.const 1))).mono ?_
  intro h
  have est := s (h+1) (Nat.succ_pos _)
  rw [pow_one] at est
  exact Nat.find_min' _ (est.larger (Nat.pow_le_pow_right (by decide) (Nat.le_succ _)) le_rfl le_rfl)

theorem price (r b : ℕ) : Bound r (Short.price b) := by
  induction r generalizing b with
  | zero => exact starting b
  | succ r ih =>
    cases b with
    | zero => exact (Bound.const 2).mono fun _ => Nat.find_min' _ (Timeline.base _)
    | succ b => exact improve (Nat.succ_pos _) (ih _)

theorem poly_exp (k : ℕ) : ∃ C : ℕ, ∀ n : ℕ, n^k ≤ C*2^n := by
  have e := (tendsto_pow_const_div_const_pow_of_one_lt k (by norm_num : (1:ℝ) < 2)).eventually
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1))
  obtain ⟨N,h⟩ := eventually_atTop.1 e
  refine ⟨N^k+1,fun n => ?_⟩
  rcases le_total N n with l|l
  · have a : (n:ℝ)^k / 2^n < 1 := h n l
    have g : (n:ℝ)^k < 2^n := (div_lt_one (by positivity)).mp a
    have x : n^k < 2^n := by exact_mod_cast g
    exact x.le.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  · exact ((Nat.pow_le_pow_left l k).trans (Nat.le_succ _)).trans
      (Nat.le_mul_of_pos_right _ (by positivity))

theorem log_linear (k : ℕ) : ∃ C, ∀ m, (Repetition.bits m+2)^k ≤ C*(m+1) := by
  obtain ⟨C,h⟩ := poly_exp k
  refine ⟨C*8,fun m => ?_⟩
  have a : 2^Nat.log 2 m ≤ m+1 := by
    rcases eq_or_ne m 0 with rfl|e
    · simp
    · exact (Nat.pow_log_le_self 2 e).trans (Nat.le_succ _)
  refine (h _).trans ?_
  rw [Repetition.bits,Nat.add_assoc (Nat.log 2 m),pow_add,mul_assoc]
  apply Nat.mul_le_mul_left
  rw [mul_comm]
  exact Nat.mul_le_mul_left 8 a

theorem linear_bound {f : ℕ → ℕ} (a : Bound (r+1) f) :
    ∃ C, ∀ m, f m ≤ C*(steps r m + 1) := by
  obtain ⟨k,h⟩ := a.power_bound
  obtain ⟨C,g⟩ := log_linear k
  refine ⟨C,fun m => (h _).trans ?_⟩
  rw [steps_succ]
  exact g _

end
end Voronoi.Recursive
