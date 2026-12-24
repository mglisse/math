import Voronoi.Joint.Digits

/-!
# A leaf is visited before its children
-/

namespace Voronoi.Joint

open Finset Timeline Endpoint Log Exponent.Spatial Orders.Space
open scoped Classical
noncomputable section

variable {α β γ ι κ : Type} {s t l k m n b C D L r h : ℕ}
variable {u : ι → ℕ} {i j w : ι}

namespace Tree

variable [Fintype ι] [LinearOrder ι]
variable (f : Tree u) (d : Bool)

def tie (i : ι) := (index univ i : ℝ) / base ι

theorem tie_low (i : ι) : 0 ≤ tie i := div_nonneg (by positivity) (base_pos ι).le
theorem tie_high (i : ι) : tie i ≤ 1/100 := by
  rw [tie,div_le_iff₀ (base_pos ι),base]
  have x : (index univ i : ℝ) < Fintype.card ι := by exact_mod_cast index_bound i
  linarith

theorem tie_lt (a : i < j) : tie i < tie j := by
  apply div_lt_div_of_pos_right _ (base_pos ι)
  exact_mod_cast index_strict univ (mem_univ i) (mem_univ j) a

def digit (i : ι) (t : ℕ) :=
  100 * (label d (f.room t i) : ℝ) + if t = u i then tie i else 1

def part (i : ι) (k : ℕ) := ∑ t ∈ range k, f.digit d i t * step ι t

def pos (i : ι) := f.part d i (u i+1)

theorem part_succ (i : ι) (t : ℕ) :
    f.part d i (t+1) = f.part d i t + f.digit d i t * step ι t := sum_range_succ ..

theorem digit_bound (i : ι) (t) :
    0 ≤ f.digit d i t ∧ f.digit d i t + 1/100 ≤ base ι / 100 := by
  have x : (label d (f.room t i) : ℝ) ≤ Fintype.card ι := by exact_mod_cast label_le d (f.room t i)
  have y : 0 ≤ (label d (f.room t i) : ℝ) := by positivity
  unfold digit base
  split <;> constructor <;> linarith [tie_low i,tie_high i]

theorem tail (i : ι) (m) (a : t ≤ m) :
    0 ≤ f.part d i (m+1) - f.part d i (t+1) ∧
    f.part d i (m+1) - f.part d i (t+1) + step ι m / 100 ≤ step ι t / 100 := by
  induction m,a using Nat.le_induction with
  | base => simp
  | succ k _ ih =>
    rw [part_succ _ _ _ (k+1)]
    obtain ⟨p,q⟩ := f.digit_bound d i (k+1)
    have e := mul_le_mul_of_nonneg_right q (step_pos ι (k+1)).le
    have x : 0 ≤ f.digit d i (k+1) * step ι (k+1) := mul_nonneg p (step_pos ι (k+1)).le
    -- Multiply the one-step digit bound by the smaller unit.
    constructor
    · linarith only [ih.1,x]
    · linarith only [ih.2,e,step_succ ι k]

theorem estimate (i : ι) (a : t ≤ u i) :
    f.pos d i - f.part d i t ∈ Set.Icc (f.digit d i t * step ι t)
      ((f.digit d i t+1/100) * step ι t) := by
  have e := f.tail d i (u i) a
  rw [part_succ _ _ _ t] at e
  unfold pos
  constructor <;> linarith only [e.1,e.2,step_pos ι (u i)]

end Tree

end
end Voronoi.Joint
