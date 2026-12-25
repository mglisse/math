import Voronoi.PathGrid.Points

/-!
# Applying the local test in the order of either traversal
-/

namespace Voronoi.PathGrid

open Finset Exponent Exponent.Count SpatialTree Exponent.Spatial Branches
open scoped Classical
noncomputable section

variable {E α ι κ β : Type} [MetricSpace E] {S : Finset E} {f : Levels S}
variable [Fintype α] [LinearOrder α] [Fintype ι]
variable {p q : ι → Node f} {g : ι → Finset α} {w : Node f → ℕ}
variable {H : α × α → Node f → Node f → Prop} {z : ι → Finset α → β}
variable {C D G K L M n m h k b t : ℕ} {R : ℝ}

theorem available [Nonempty ι] (s : Across g p q H)
    (size : Fintype.card α ≤ 2^h) (card : Fintype.card ι ≤ 2^h) (o : 1 ≤ R)
    (pack : Packing (E × ℝ) (64*(8*1+2)^4) D)
    (pk : Packing (E × ℝ) (64*(8*(1*R)+2)^4) m) (pb : 0 < b)
    (test : PathTest H (rank h) (D*2) b C R) (tr : Traversal w) :
    TreeBudget.Available g p q w (FourthGrid.fee D m b (rank h))
      (FourthGrid.fee D m b (rank h)*C) := by
  intro _ z B t y₀
  obtain ⟨T,ne,y,l,d⟩ := points s size card
  let u : ↥T → Node f := Subtype.val
  letI : Nonempty ↥T := ne.to_subtype
  letI order : LinearOrder ↥T := LinearOrder.lift' (w ∘ u) ((injective tr).comp Subtype.val_injective)
  have ord : @StrictMono ↥T ℕ order.toPreorder _ (w ∘ u) := fun _ _ h => h
  choose! r a b x using d
  let A (e) := (B e).image (r e)
  have read (e i) (h : i ∈ B e) :
      p i ≤ u (r e i) ∧ u (r e i) ≤ q i ∧ H e (p i) (u (r e i)) :=
    ⟨a e i (y₀.actual h),b e i (y₀.actual h),x e i (y₀.actual h)⟩
  have used (e j) (h : j ∈ A e) : ∃ i ∈ B e, r e i = j := mem_image.mp h
  obtain ⟨a₀,c⟩ := located tr t y₀ r read used
  have small : Fintype.card ↥T ≤ 2^rank h := (Fintype.card_coe _).trans_le y
  have sm : Fintype.card α ≤ 2^rank h := size.trans
    (Nat.pow_le_pow_right (by decide) (by unfold rank; omega))
  refine ⟨↥T,inferInstance,inferInstance,u,fun i => ⟨q i,l i⟩,A,ord,fun i => rfl,?_,?_⟩
  · refine FourthGrid.budget (Node.ranks tr) (fun _ => mem_univ _) ord sm small ?_ o
      (Node.packing pack) (Node.packing pk) pb (test _ u A a₀ small c)
    rintro e ⟨j,h⟩
    obtain ⟨i,v,_⟩ := used e j h
    exact mem_biUnion.mpr ⟨_,mem_image_of_mem _ (mem_univ i),y₀.actual v⟩
  intro e i h
  exact ⟨r e i,mem_image_of_mem _ h,(read e i h).1,(read e i h).2.1⟩

end
end Voronoi.PathGrid
