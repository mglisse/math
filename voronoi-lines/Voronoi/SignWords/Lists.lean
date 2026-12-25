import Voronoi.SignWords.Combine

/-!
# A polynomial list of all possible words
-/

namespace Voronoi.SignWords

open Finset ThomCuts
open scoped Classical
noncomputable section

variable {ι : Type} {W U J : Finset ι} {C : Finset ℝ} {a : ℝ} {H : ι → ℝ}
variable {i j : ι} {m b n : ℕ} {P : ι → Prop}

def words (W : Finset ι) (H : ι → ℝ) : ℕ → Finset (Finset ι)
  | 0 => {∅, W}
  | m+1 => extend W H (words W H m)

def count (b m : ℕ) := ((b+1)*(b+1)*4)^m*2

theorem size (H : ι → ℝ) (u : W.card ≤ b) (m : ℕ) :
    (words W H m).card ≤ count b m := by
  induction m with
  | zero =>
    rw [words,count,pow_zero,one_mul]
    exact card_le_two
  | succ m ih =>
    rw [words,count,pow_succ',Nat.mul_assoc]
    refine card_image_le.trans ?_
    rw [card_product,card_product,card_product,
      show (univ : Finset (Bool × Bool)).card = 4 by decide, ← Nat.mul_assoc]
    have w := (starts_size W H).trans (Nat.add_le_add_right u 1)
    exact Nat.mul_le_mul (Nat.mul_le_mul_right 4 (Nat.mul_le_mul w w)) ih

theorem include_start (W : Finset ι) (H : ι → ℝ) (m : ℕ) :
    words W H 0 ⊆ words W H m := by
  induction m with
  | zero => exact Subset.rfl
  | succ m ih =>
    intro J l
    have e : (∅ : Finset ι) ∈ starts W H := mem_insert_self ..
    refine mem_image.mpr ⟨((∅,∅),(false,false),J),
      mem_product.mpr ⟨mem_product.mpr ⟨e,e⟩,mem_product.mpr ⟨mem_univ _,ih l⟩⟩,?_⟩
    simp [join]

end
end Voronoi.SignWords
