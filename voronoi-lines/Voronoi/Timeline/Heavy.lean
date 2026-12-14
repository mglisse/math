import Voronoi.Timeline.Blocks

/-!
# Sharing the price events between a list and its contraction
-/

namespace Voronoi.Timeline

open Finset
open scoped Classical
noncomputable section

variable {α β ι κ : Type} [Fintype α] [LinearOrder ι] [LinearOrder κ]
variable {H G E F : Finset (α × α)} {A B : α × α → Finset ι}
variable {P : α → Finset ι} {T : Finset ι} {U : Finset κ} {z : ι → κ}
variable {a b d k m n r s t u D X Y Z : ℕ}

/-- Keep the events at a label in a block only if there are at least
u of them. -/
def heavy (u : ℕ) (P : α → Finset ι) (x : α) : Finset ι :=
  if u ≤ (P x).card then P x else ∅

omit [Fintype α] [LinearOrder ι] in
theorem heavy_sub (u : ℕ) (P : α → Finset ι) (x : α) :
    heavy u P x ⊆ P x := by
  unfold heavy
  split
  · exact Subset.rfl
  · exact empty_subset _

def heavyMass (u : ℕ) (U : Finset κ) (z : ι → κ) (P : α → Finset ι) :=
  ∑ j ∈ U, weight (heavy u (withinBlock z j P))

theorem heavy_le (u : ℕ) (g : Blocks T U z) (v : Valid P T) :
    heavyMass u U z P ≤ weight P := by
  rw [← g.weight v]
  exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => card_le_card (heavy_sub _ _ _)

omit [Fintype α] [LinearOrder ι] in
theorem share_block (u : ℕ) (P : α → Finset ι) (z : ι → κ) (x : α) (j : κ) :
    u * (if j ∈ contract z P x then 1 else 0) +
        u * (heavy u (withinBlock z j P) x).card ≤
      u * (part z j (P x)).card + (heavy u (withinBlock z j P) x).card := by
  simp only [heavy,withinBlock]
  split_ifs with a b b
  · omega
  · obtain ⟨i,m,e⟩ := mem_image.mp a
    have r : 1 ≤ (part z j (P x)).card :=
      card_pos.mpr ⟨i,mem_part.mpr ⟨m,e⟩⟩
    simp only [card_empty,mul_zero,add_zero]
    exact Nat.mul_le_mul_left _ r
  · simp
  · simp

theorem share (u : ℕ) (g : Blocks T U z) (v : Valid P T) :
    u * weight (contract z P) + u * heavyMass u U z P ≤
      u * weight P + heavyMass u U z P := by
  have x (a : α) :
      u * (contract z P a).card +
          u * ∑ j ∈ U, (heavy u (withinBlock z j P) a).card ≤
        u * (P a).card + ∑ j ∈ U, (heavy u (withinBlock z j P) a).card := by
    have o := sum_le_sum (s:=U) fun j _ => share_block u P z a j
    have sub : contract z P a ⊆ U := g.image (v _)
    have eq : U.filter (· ∈ contract z P a) = contract z P a := by
      ext t; exact mem_filter.trans ⟨And.right,fun x => ⟨sub x,x⟩⟩
    rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,← sum_filter,
      eq,sum_const,smul_eq_mul,mul_one,g.sum (v a)] at o
    exact o
  have q := sum_le_sum (s:=univ) fun a _ => x a
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum] at q
  unfold heavyMass weight
  rw [sum_comm (s:=U)]
  exact q

end
end Voronoi.Timeline
