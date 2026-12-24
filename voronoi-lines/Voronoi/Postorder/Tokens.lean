import Voronoi.Postorder.Cells

/-!
# Counting labels placed in nested cells
-/

namespace Voronoi.Postorder

open Finset Timeline
open scoped Classical
noncomputable section

variable {α ι : Type} [LinearOrder ι]
variable {V : Finset α} {T : Finset ι} {U : Finset ℕ}
variable {r : α → ℕ} {S : α → Finset ι} {z : ι → ℕ}
variable {x y : α} {i j k l t : ι} {a b d m n h u v : ℕ}
variable {F : Finset (Finset α)} {p : α → ℕ} {A B C D : Finset α}
variable {M : α → Finset (Finset α)}

/-- A token at a cell uses one of the labels in that cell.
If a label is used twice along a path, any higher label in the first
cell must have finished before the second cell. -/
structure Tokens (V : Finset α) (F : Finset (Finset α)) (r : α → ℕ)
    (M : α → Finset (Finset α)) : Prop where
  inside : ∀ ⦃x⦄, x ∈ V → M x ⊆ F
  member : ∀ ⦃x A⦄, x ∈ V → A ∈ M x → x ∈ A
  stop : ∀ ⦃x y⦄, x ∈ V → y ∈ V → x ≠ y → r x ≤ r y →
    ∀ ⦃A B C⦄, A ∈ M x → B ∈ M x → C ∈ M y →
      A ⊂ B → y ∈ A → B ⊆ C → False

theorem Tokens.avoid (g : Tree V F p) (e : Tokens V F r M) :
    Avoid V r (fun x => (M x).image (key p)) := by
  intro x y a b n l i j k u t x₁ y₁ x₂ x₃ y₂ u₁ u₂ u₃ u₄
  obtain ⟨A,mA,rfl⟩ := mem_image.mp x₁
  obtain ⟨B,mB,rfl⟩ := mem_image.mp y₁
  obtain ⟨C,mC,rfl⟩ := mem_image.mp x₂
  obtain ⟨D,mD,rfl⟩ := mem_image.mp x₃
  obtain ⟨E,mE,rfl⟩ := mem_image.mp y₂
  have AC := g.grow (e.inside a mA) (e.inside a mC) (e.member a mA) (e.member a mC) (u₁.trans u₂)
  have BC := g.between (e.inside a mA) (e.inside b mB) (e.inside a mC) AC u₁ u₂
  have CD := g.grow (e.inside a mC) (e.inside a mD) (e.member a mC) (e.member a mD) u₃.le
  have yC := BC (e.member b mB)
  have DE := g.grow (e.inside a mD) (e.inside b mE) (CD yC) (e.member b mE) u₄
  exact e.stop a b n l mC mD mE
    (Finset.ssubset_iff_subset_ne.mpr ⟨CD,fun eq => u₃.ne (congrArg (key p) eq)⟩) yC DE

def cost (n : ℕ) := factor (Nat.log 2 n+2)*5

theorem cost_mono : Monotone cost := by
  intro a b e
  have g := Nat.log_mono_right (b:=2) e
  exact Nat.mul_le_mul_right _ (Nat.add_le_add_left
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right
      (Nat.log_mono_right (Nat.add_le_add_right g 2)) 1)) 32)

theorem Tokens.count [LinearOrder α] (g : Tree V F p) (e : Tokens V F r M)
    (size : V.card ≤ n) : ∑ x ∈ V, (M x).card ≤ cost n * V.card := by
  rcases V.eq_empty_or_nonempty with h|h
  · simp [h]
  let d := Nat.log 2 V.card
  have low : 2^d ≤ V.card := Nat.pow_log_le_self _ (card_pos.mpr h).ne'
  have high : V.card < 2^(d+1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) _
  have bound : (F.image (key p)).card ≤ 2^(d+2) := by
    rw [pow_succ]
    have := g.size
    exact card_image_le.trans (by omega)
  have sub : OnTimes V (fun x => (M x).image (key p)) (F.image (key p)) :=
    fun x m => image_mono _ (e.inside m)
  calc
    _ = ∑ x ∈ V, ((M x).image (key p)).card := sum_congr rfl fun x m =>
      (card_image_of_injOn (g.inj.mono (show (↑(M x) : Set (Finset α)) ⊆ ↑F from e.inside m))).symm
    _ ≤ factor (d+2) * (V.card + 2^(d+2)) := (e.avoid g).count sub bound
    _ ≤ cost V.card * V.card := by
      unfold cost
      rw [mul_assoc]
      exact Nat.mul_le_mul_left _ (by rw [pow_add]; omega)
    _ ≤ cost n * V.card := Nat.mul_le_mul_right _ (cost_mono size)

end
end Voronoi.Postorder
