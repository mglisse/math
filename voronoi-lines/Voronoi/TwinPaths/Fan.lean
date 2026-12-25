import Voronoi.TwinPaths.Add

/-!
# Cuts available along one dyadic path
-/

namespace Voronoi.TwinPaths

open Finset Agreement Synchrony
open scoped Classical
noncomputable section

variable {a b c d i j k l r s t u n m h p q H K M N : ℕ}
variable {f g x y : ℕ → ℕ} {R S : ℕ → ℕ → Prop}
open Repetition (row span row_low row_high)

def fan (h z : ℕ) := (range h).biUnion fun i => boundaries i (row i z)

theorem fan_size (h z : ℕ) : (fan h z).card ≤ h*3 :=
  (card_biUnion_le.trans (sum_le_sum (fun i _ => boundaries_size i _))).trans_eq
    (by simp)

def Hits (h z a b : ℕ) := ∃ i ∈ fan h z, a < i ∧ i ≤ b

/-- The smallest common block of the two ends contains the reference. -/
def Touch (a b z : ℕ) := row (index a b) z = row (index a b) a

theorem Touch.middle (t : a < b) (x : a ≤ c) (y : c ≤ b) : Touch a b c :=
  ((divides t).same x y le_rfl).symm

theorem low (t : a < b) (p : a / 2^h = b / 2^h) : index a b < h := by
  by_contra! e
  exact (divides t).ne e p

theorem Touch.hits (w : Touch a b c) (t : a < b) (p : a / 2^h = b / 2^h) :
    Hits h c a b := by
  obtain ⟨v,u,d⟩ := separate ((divides t).ne le_rfl) (le_refl a) t.le
  refine ⟨v,mem_biUnion.mpr ⟨_,mem_range.mpr (low t p),?_⟩,d⟩
  rw [show row (index a b) c = _ from w]
  exact u

theorem outside_left (z : Touch a b c) (u : d ≤ a) (t : a < b)
    (p : a / 2^h = b / 2^h) (r : ¬Touch a b d) : Hits h c d a := by
  let i := index a b
  have l : row i d < row i a := lt_of_le_of_ne (Nat.div_le_div_right u) r
  refine ⟨row i c*span i,mem_biUnion.mpr ⟨i,mem_range.mpr (low t p),mem_insert_self ..⟩,?_⟩
  rw [show row i c = row i a from z]
  exact ⟨(row_high rfl).trans_le (Nat.mul_le_mul_right _ l),row_low rfl⟩

theorem outside_right (z : Touch a b c) (u : b ≤ d) (t : a < b)
    (p : a / 2^h = b / 2^h) (r : ¬Touch a b d) : Hits h c b d := by
  let i := index a b
  have ra : row i a = row i b := (divides t).1
  have l : row i b < row i d := lt_of_le_of_ne (Nat.div_le_div_right u)
    fun e => r (e.symm.trans ra.symm)
  refine ⟨(row i c+1)*span i,mem_biUnion.mpr ⟨i,mem_range.mpr (low t p),
    by simp [boundaries]⟩,?_⟩
  rw [show row i c = row i b from Eq.trans z ra]
  exact ⟨row_high rfl,(Nat.mul_le_mul_right _ l).trans (row_low rfl)⟩

end
end Voronoi.TwinPaths
