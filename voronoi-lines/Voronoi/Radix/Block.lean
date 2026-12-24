import Voronoi.Radix.Size

/-!
# The first common block of two light depths
-/

namespace Voronoi.Radix

open Finset Repetition
open scoped Classical
noncomputable section

variable {h j i a b x y k m n u v : ℕ}

/-- Scale j uses pieces of length (base h)^j. -/
def piece (h j a : ℕ) := a / base h ^ j

theorem piece_step (h j a : ℕ) : piece h (j+1) a = piece h j a / base h := by
  rw [piece,piece,pow_succ,Nat.div_div_eq_div_mul]

theorem same_block (p : a < b) (e : b ≤ h+2) :
    ∃ j < levels h, piece h j a < piece h j b ∧
      piece h (j+1) a = piece h (j+1) b := by
  have y : ∃ t, piece h t a = piece h t b := by
    refine ⟨levels h,?_⟩
    exact (Nat.div_eq_of_lt ((p.trans_le e).trans (reach _))).trans
      (Nat.div_eq_of_lt (e.trans_lt (reach _))).symm
  have z := Nat.find_spec y
  have m : Nat.find y ≤ levels h := Nat.find_min' y
    ((Nat.div_eq_of_lt ((p.trans_le e).trans (reach _))).trans
      (Nat.div_eq_of_lt (e.trans_lt (reach _))).symm)
  generalize q : Nat.find y = w at z m
  cases w with
  | zero =>
    simp [piece] at z
    omega
  | succ j =>
    have t : j < Nat.find y := by omega
    exact ⟨j,m,lt_of_le_of_ne (Nat.div_le_div_right p.le) (Nat.find_min y t),z⟩

/-- Only the boundaries between the first and last occupied pieces
will be needed. -/
def boundaries (h j a b : ℕ) :=
  (Ioc (piece h j a) (piece h j b)).image fun t => t * base h ^ j - 1

theorem boundaries_card (e : piece h (j+1) a = piece h (j+1) b) :
    (boundaries h j a b).card ≤ base h := by
  rw [piece_step,piece_step] at e
  have f := Nat.lt_mul_div_succ (piece h j b) (base_pos h)
  rw [← e,mul_add,mul_one,mul_comm (base h)] at f
  have := Nat.div_mul_le_self (piece h j a) (base h)
  refine card_image_le.trans ?_
  rw [Nat.card_Ioc]
  omega

theorem between (q : k ∈ boundaries h j a b) : a ≤ k ∧ k < b := by
  obtain ⟨t,z,rfl⟩ := mem_image.mp q
  obtain ⟨l,r⟩ := mem_Ioc.mp z
  have m : 0 < base h ^ j := pow_pos (base_pos h) _
  have x := (Nat.div_lt_iff_lt_mul m).mp l
  have y := (Nat.le_div_iff_mul_le m).mp r
  omega

end
end Voronoi.Radix
