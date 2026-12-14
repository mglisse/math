import Voronoi.Timeline.Global
import Voronoi.Timeline.Heavy
import Voronoi.Timeline.Ranks

/-!
# Pairs confined to one group
-/

namespace Voronoi.Timeline

open Finset
open scoped Classical
noncomputable section

variable {α β ι κ : Type} [Fintype α] [LinearOrder ι] [LinearOrder κ]
variable {H G E F : Finset (α × α)} {A B : α × α → Finset ι}
variable {P : α → Finset ι} {T : Finset ι} {U : Finset κ} {z : ι → κ}
variable {a b d k m n r s t u D X Y Z : ℕ}

/- If an edge uses only one block, it contributes at most one copy there. -/
omit [Fintype α] [LinearOrder ι] in
theorem contracted_once (one : ∀ e ∈ E, ¬ multiple A z e) :
    mass E (contract z A) ≤ E.card := by
  calc
    _ ≤ ∑ _e ∈ E, 1 := by
      refine sum_le_sum fun e he => card_le_one.mpr ?_
      intro i hi j hj
      obtain ⟨x,m,rfl⟩ := mem_image.mp hi
      obtain ⟨y,n,rfl⟩ := mem_image.mp hj
      exact le_antisymm (le_of_not_gt fun h => one e he ⟨y,n,x,m,h⟩)
        (le_of_not_gt fun h => one e he ⟨x,m,y,n,h⟩)
    _ = _ := by simp

theorem single_group (s : Estimate b m X Y) (l : Limit E A b D)
    (a : Inside E A T) (v : Valid P T) (c : Charged E A P)
    (size : T.card ≤ m) (pay : 2 * u ≤ X) :
    mass E A ≤ X * E.card + Y * D * weight (heavy u P) := by
  let p := fun e : α × α => u ≤ (P e.1).card ∧ u ≤ (P e.2).card
  have sub : E.filter p ⊆ E := filter_subset _ _
  have small : mass (E.filter p) A ≤ X * (E.filter p).card + Y * D * weight (heavy u P) := by
    refine s size (fun e h => a e (sub h)) (fun x => (heavy_sub _ _ _).trans (v x))
      (l.sub sub fun _ _ => Subset.rfl) ?_
    intro e h
    obtain ⟨he,h₁,h₂⟩ := mem_filter.mp h
    simp only [heavy,if_pos h₁,if_pos h₂]
    exact c e he
  have light : mass (E.filter fun e => ¬ p e) A ≤ X * (E.filter fun e => ¬ p e).card := by
    calc
      _ ≤ ∑ _e ∈ E.filter (fun e => ¬ p e), X := by
        refine sum_le_sum ?_
        intro e h
        obtain ⟨he,hp⟩ := mem_filter.mp h
        obtain ⟨h₁,h₂⟩ := c e he
        have r := h₁.bound
        have t := h₂.bound
        unfold p at hp
        omega
      _ = _ := by simp [Nat.mul_comm]
  rw [split_mass p,← card_filter_add_card_filter_not (s:=E) p, mul_add]
  omega

theorem local_cost (s : Estimate b m X Y) (l : Limit E A b D)
    (g : Blocks T U z) (a : Inside E A T) (v : Valid P T) (c : Charged E A P)
    (one : ∀ e ∈ E, ¬ multiple A z e) (small : ∀ j ∈ U, (part z j T).card ≤ m)
    (pay : 2 * u ≤ X) :
    mass E A ≤ X * E.card + Y * D * heavyMass u U z P := by
  have sub (j : κ) : present E A z j ⊆ E := filter_subset _ _
  calc
    _ ≤ X * mass E (contract z A) + Y * D * heavyMass u U z P := by
      rw [← g.mass a,← g.present_sum a,heavyMass,mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun j h => ?_
      rw [blocks_present]
      exact single_group s (l.sub (sub j) (fun _ _ => part_sub _ _ _))
        (fun e he => part_mono z j (a e (sub j he))) (fun x => part_mono z j (v x))
        ((c.in_block g a v j).sub (sub j) fun _ _ => Subset.rfl) (small j h) pay
    _ ≤ _ := Nat.add_le_add_right (Nat.mul_le_mul_left _ (contracted_once one)) _

end
end Voronoi.Timeline
