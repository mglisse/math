import Voronoi.ContactPoints

/-!
# Converting generic families to sets of affine lines
-/

namespace Voronoi.Lines

open Exponent Exponent.Nearest Arbitrary Set
open scoped Classical RealInnerProductSpace
noncomputable section

variable {α : Type} [Fintype α] {L : α → Site R3}

/-- Reindex a generic family and realize it as a set of affine lines.
The geometric general-position condition uses only Mathlib projections. -/
theorem affine_generic {V : Finset (AffineSubspace ℝ R3)} (g : Generic L) (E : α ≃ ↥V)
    (eq : ∀ i : V, Set.range (L (E.symm i)).atStation = (i.val : Set R3)) :
    lineGeneralPosition V := by
  let M (i : V) := L (E.symm i)
  have ne (i) (m : i ∈ V) : Nonempty ↥(i : AffineSubspace ℝ R3) := by
    have a := Set.range_nonempty (L (E.symm ⟨i,m⟩)).atStation
    rw [eq] at a
    exact a.to_subtype
  refine ⟨?_,ne,?_⟩
  · intro i hi j hj d
    let a : V := ⟨i,hi⟩
    let b : V := ⟨j,hj⟩
    have se : E.symm a ≠ E.symm b := fun u => d (congrArg Subtype.val (E.symm.injective u))
    constructor
    · apply Set.disjoint_left.mpr
      intro p hp hq
      obtain ⟨t,tq⟩ := (show p ∈ Set.range (L (E.symm a)).atStation by rw [eq]; exact hp)
      obtain ⟨s,sq⟩ := (show p ∈ Set.range (L (E.symm b)).atStation by rw [eq]; exact hq)
      exact g.skew.disjoint _ _ se t s (tq.trans sq.symm)
    · have e := nonparallel (a:=M a) (b:=M b) (g.skew.angle _ _ se)
      have form (k : V) : affine (M k) = k.val :=
        SetLike.coe_injective ((affine_range (M k)).symm.trans (eq k))
      rw [form,form] at e
      exact e
  · intro x
    let f (i : nearestLines V x) : α := E.symm ⟨i.val,i.property.1⟩
    have inj : Function.Injective f := by
      intro i j e
      exact Subtype.ext (congrArg (fun k : V => k.val) (E.symm.injective e))
    have wins (i : nearestLines V x) : f i ∈ winners L x := by
      have m := (nearest_iff (F:=M) eq (x:=x) ⟨i.val,i.property.1⟩).mp i.property
      exact (win_project (L:=M) (M:=L) E.symm.surjective (fun _ => rfl)).mp m
    have u := independent (g.regular (exact_winners _ _)) inj wins
    convert u using 1
    funext i
    letI : Nonempty ↥(⟨i.val,i.property.1⟩ : V).val := ne i.val i.property.1
    exact projection (a:=L (f i)) (eq ⟨i.val,i.property.1⟩) x

/-- The same affine realization preserves the whole set of nearest labels
at every point. This also transfers counts of distinct nearest sets. -/
theorem affine_copy (g : Generic L) :
    ∃ V : Finset (AffineSubspace ℝ R3), V.card = Fintype.card α ∧
      (∀ j ∈ V, Module.finrank ℝ j.direction = 1) ∧ lineGeneralPosition V ∧
      (features L).ncard ≤ (lineDiagram V).ncard ∧
      ∃ f : α → AffineSubspace ℝ R3, Function.Injective f ∧
        ∀ x : R3, nearestLines V x = f '' (winners L x : Set α) := by
  let f (i : α) := affine (L i)
  have inj : Function.Injective f := by
    intro i j e
    by_contra ne
    have mem : (L i).atStation 0 ∈ Set.range (L j).atStation := by
      rw [affine_range,show affine (L j) = affine (L i) from e.symm,← affine_range]
      exact ⟨_,rfl⟩
    obtain ⟨t,h⟩ := mem
    exact g.skew.disjoint j i (Ne.symm ne) t 0 h
  let V := Finset.univ.image f
  let F (i : α) : ↥V := ⟨f i,Finset.mem_image_of_mem f (Finset.mem_univ _)⟩
  have bij : Function.Bijective F := by
    refine ⟨fun i j e => inj (congrArg Subtype.val e),?_⟩
    rintro ⟨i,hi⟩
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
    exact ⟨j,rfl⟩
  let E := Equiv.ofBijective F bij
  let M (i : ↥V) := L (E.symm i)
  have card : V.card = Fintype.card α :=
    (Finset.card_image_of_injective _ inj).trans Finset.card_univ
  have eq (i : ↥V) : Set.range (M i).atStation = (i.val : Set R3) := by
    obtain ⟨j,rfl⟩ := E.surjective i
    rw [show M (E j) = L j by simp [M],affine_range]
    rfl
  refine ⟨V,card,?_,affine_generic g E eq,?_,f,inj,?_⟩
  · intro j hj
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hj
    exact dimension _
  · rw [Lines.diagram_card eq,card_features,card_features]
    exact project_le E.surjective (fun i => by simp [M])
  · intro x
    ext a
    have test (j : ↥V) : j.val ∈ nearestLines V x ↔ E.symm j ∈ winners L x :=
      (nearest_iff eq j).trans (win_project (L:=M) (M:=L) E.symm.surjective (fun _ => rfl))
    constructor
    · intro h
      let j : V := ⟨a,h.1⟩
      exact ⟨_,(test j).mp h,congrArg Subtype.val (E.apply_symm_apply j)⟩
    rintro ⟨i,hi,rfl⟩
    exact (test (E i)).mpr (by rw [E.symm_apply_apply]; exact hi)

theorem affines (g : Generic L) :
    ∃ V : Finset (AffineSubspace ℝ R3), V.card = Fintype.card α ∧
      (∀ j ∈ V, Module.finrank ℝ j.direction = 1) ∧
      lineGeneralPosition V ∧ (features L).ncard ≤ (lineDiagram V).ncard := by
  obtain ⟨V,c,d,h,b,_⟩ := affine_copy g
  exact ⟨V,c,d,h,b⟩

end
end Voronoi.Lines
