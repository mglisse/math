import Voronoi.Joint.Line

/-!
# The real coordinate for a nested family of partitions
-/

namespace Voronoi.Joint

open Finset Timeline Endpoint Log Exponent.Spatial Orders.Space
open scoped Classical
noncomputable section

variable {α β γ ι κ : Type} {s t l k m n b C D L r h : ℕ}
variable {u : ι → ℕ} {i j w : ι}

/-- Equality in a room at a later cutoff implies equality at
every earlier cutoff. Only rooms up to a leaf's own time are used. -/
structure Tree (u : ι → ℕ) where
  room : ℕ → ι → ι
  earlier : ∀ {i j s t}, s ≤ t → t ≤ u i → t ≤ u j → room t i = room t j →
    room s i = room s j

variable (ι : Type) [Fintype ι]

def base : ℝ := 10^6 * (Fintype.card ι + (1:ℝ))
def step (t : ℕ) := (base ι)⁻¹ ^ t

theorem base_big : 10^6 ≤ base ι := by
  unfold base
  have : 0 ≤ (Fintype.card ι : ℝ) := by positivity
  linarith

theorem base_pos : 0 < base ι := lt_of_lt_of_le (by norm_num) (base_big ι)
theorem step_pos (t) : 0 < step ι t := pow_pos (inv_pos.mpr (base_pos ι)) _

theorem step_succ (t) : base ι * step ι (t+1) = step ι t := by
  unfold step
  rw [pow_succ',← mul_assoc,mul_inv_cancel₀ (base_pos ι).ne',one_mul]

theorem smaller (h : s ≤ t) : step ι t ≤ step ι s := by
  induction t,h using Nat.le_induction with
  | base => exact le_rfl
  | succ t _ ih =>
    refine le_trans ?_ ih
    rw [← step_succ ι t]
    exact le_mul_of_one_le_left (step_pos ι _).le
      ((by norm_num : (1:ℝ) ≤ 10^6).trans (base_big ι))

theorem much_smaller (h : s < t) : 100 * step ι t ≤ step ι s := by
  calc
    _ ≤ base ι * step ι (s+1) := mul_le_mul
      ((by norm_num : (100:ℝ) ≤ 10^6).trans (base_big ι)) (smaller ι h)
        (step_pos ι _).le (base_pos ι).le
    _ = _ := step_succ ι s

variable {ι : Type} [Fintype ι] [LinearOrder ι]
variable {i j : ι}

def label (d : Bool) (x : ι) :=
  if d then Fintype.card ι - index univ x else index univ x

theorem index_bound (x : ι) : index univ x < Fintype.card ι := by
  simpa only [card_univ] using index_lt (mem_univ x)

theorem label_le (d : Bool) (x : ι) : label d x ≤ Fintype.card ι := by
  unfold label
  split
  · exact Nat.sub_le ..
  · exact (index_bound _).le

theorem label_lt (d : Bool) (a : i < j) : label d i < label d j ↔ d = false := by
  have g : index univ i < index univ j :=
    index_strict univ (mem_univ _) (mem_univ _) a
  have l := index_bound j
  cases d <;> simp only [label, Bool.false_eq_true, if_false, if_true,
    Bool.true_eq_false, iff_true, iff_false] <;> omega

theorem label_inj (d : Bool) : Function.Injective (label d : ι → ℕ) := by
  intro i j e
  apply (index_strict univ).injOn (mem_univ i) (mem_univ j)
  have := index_bound i
  have := index_bound j
  cases d <;> simp [label] at e <;> omega

end
end Voronoi.Joint
