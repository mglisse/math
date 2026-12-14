import Voronoi.Timeline.Repetitions

/-!
# The cost of pairs occurring in more than one group
-/

namespace Voronoi.Timeline

open Finset
open scoped Classical
noncomputable section

variable {α β ι κ : Type} [Fintype α] [LinearOrder ι] [LinearOrder κ]
variable {H G E F : Finset (α × α)} {A B : α × α → Finset ι}
variable {P : α → Finset ι} {T : Finset ι} {U : Finset κ} {z : ι → κ}
variable {a b d k m n r s t u D X Y Z : ℕ}

omit [Fintype α] [LinearOrder ι] in
theorem split_mass (p : α × α → Prop) [DecidablePred p] :
    mass E A = mass (E.filter p) A + mass (E.filter fun e => ¬ p e) A :=
  (sum_filter_add_sum_filter_not E p fun e => (A e).card).symm

def present (E : Finset (α × α)) (A : α × α → Finset ι) (z : ι → κ) (j : κ) :=
  E.filter fun e => j ∈ contract z A e

omit [Fintype α] in
theorem Blocks.present_sum (g : Blocks T U z) (a : Inside E A T) :
    ∑ j ∈ U, (present E A z j).card = Timeline.mass E (contract z A) := by
  calc
    _ = ∑ j ∈ U, ∑ e ∈ E, if j ∈ contract z A e then 1 else 0 := by
      simp only [present,← sum_filter,sum_const_nat,Nat.mul_one]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun e he => ?_
      have sub : contract z A e ⊆ U := g.image (a e he)
      have eq : U.filter (· ∈ contract z A e) = contract z A e := by
        ext t; exact mem_filter.trans ⟨And.right,fun x => ⟨sub x,x⟩⟩
      rw [← sum_filter,eq]
      simp

omit [Fintype α] [LinearOrder ι] in
theorem blocks_present (E : Finset (α × α)) (A : α × α → Finset ι)
    (z : ι → κ) (j : κ) :
    mass E (withinBlock z j A) = mass (present E A z j) (withinBlock z j A) := by
  refine (sum_subset (filter_subset _ _) ?_).symm
  intro e m h
  by_contra r
  obtain ⟨x,l⟩ := card_pos.mp (Nat.pos_of_ne_zero r)
  obtain ⟨u,v⟩ := mem_part.mp l
  exact h (mem_filter.mpr ⟨m,mem_image.mpr ⟨x,u,v⟩⟩)

theorem Estimate.on_group (s : Estimate b m X X) (g : Blocks T U z)
    (a : Inside E A T) (v : Valid P T) (c : Charged E A P)
    (j : κ) (small : (part z j T).card ≤ m)
    (q : F ⊆ E) (l : Limit F (withinBlock z j A) b D) :
    mass F (withinBlock z j A) ≤
      X * F.card + X * D * weight (withinBlock z j P) := by
  exact s small (fun e he => part_mono z j (a e (q he))) (fun x => part_mono z j (v x)) l
    ((c.in_block g a v j).sub q fun _ _ => Subset.rfl)

theorem global_group (s : Estimate b m X X) (l : Limit E A (b+1) D)
    (g : Blocks T U z) (a : Inside E A T) (v : Valid P T) (c : Charged E A P)
    (wide : ∀ e ∈ E, multiple A z e) (j : κ) (small : (part z j T).card ≤ m) :
    mass E (withinBlock z j A) ≤
      X * (present E A z j).card + 2 * X * D * weight (withinBlock z j P) := by
  let L := present E A z j
  let p := prior A z j
  have sub : L ⊆ E := filter_subset _ _
  have sub₁ : L.filter p ⊆ E := (filter_subset _ _).trans sub
  have sub₂ : (L.filter fun e => ¬ p e) ⊆ E := (filter_subset _ _).trans sub
  have x := s.on_group g a v c j small sub₁
    (before_limit l g a sub₁ j fun _ he => (mem_filter.mp he).2)
  have y := s.on_group g a v c j small sub₂ (after_limit l g a sub₂ j (by
    intro e he
    obtain ⟨i,m,k,n,q⟩ := wide _ (sub₂ he)
    exact ⟨k,n,lt_of_le_of_lt (le_of_not_gt (fun h => (mem_filter.mp he).2 ⟨i,m,h⟩)) q⟩))
  rw [blocks_present, split_mass p]
  calc
    _ ≤ _ := Nat.add_le_add x y
    _ = _ := by
      rw [← card_filter_add_card_filter_not (s:=L) p]
      ring

theorem global_cost (s : Estimate b m X X) (l : Limit E A (b+1) D)
    (g : Blocks T U z) (a : Inside E A T) (v : Valid P T) (c : Charged E A P)
    (wide : ∀ e ∈ E, multiple A z e) (small : ∀ j ∈ U, (part z j T).card ≤ m) :
    mass E A ≤ X * mass E (contract z A) + 2 * X * D * weight P := by
  rw [← g.mass a,← g.present_sum a,← g.weight v,mul_sum, mul_sum, ← sum_add_distrib]
  exact sum_le_sum fun j h => global_group s l g a v c wide j (small j h)

end
end Voronoi.Timeline
