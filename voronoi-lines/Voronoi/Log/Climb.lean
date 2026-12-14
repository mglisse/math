import Voronoi.RealAlgebra.Paths

/-!
# Paths with one nondecreasing coordinate
-/

namespace Voronoi.Log

open Finset
open scoped Classical

variable {α β γ ι κ : Type} {s t r d n m k b h q : ℕ}
open Set RealAlgebra
open scoped unitInterval

variable {W Y : Type*} [TopologicalSpace W] [TopologicalSpace Y]
variable {S T : Set W} {U : Set Y} {f : W → ℝ} {g : Y → ℝ} {x y z : W}

def Climb (S : Set W) (f : W → ℝ) (x y : W) : Prop :=
  ∃ p : Path x y, (∀ t, p t ∈ S) ∧ Monotone (f ∘ p)

namespace Climb

theorem mono (d : Climb S f x y) (sub : S ⊆ T) : Climb T f x y := by
  obtain ⟨p,m,h⟩ := d
  exact ⟨p,fun t => sub (m t),h⟩

theorem map (d : Climb S f x y) {F : W → Y} (cont : ContinuousOn F S)
    (sub : MapsTo F S U) (same : ∀ t ∈ S, g (F t) = f t) :
    Climb U g (F x) (F y) := by
  obtain ⟨p,m,h⟩ := d
  have c := cont.mono (show Set.range p ⊆ S from by rintro _ ⟨t,rfl⟩; exact m t)
  refine ⟨p.map' c,fun t => sub (m t),?_⟩
  intro i j ij
  change g (F (p i)) ≤ g (F (p j))
  rw [same _ (m i),same _ (m j)]
  exact h ij

theorem source_mem (d : Climb S f x y) : x ∈ S := by
  obtain ⟨p,m,_⟩ := d
  simpa using m 0

theorem target_mem (d : Climb S f x y) : y ∈ S := by
  obtain ⟨p,m,_⟩ := d
  simpa using m 1

theorem through (d : Climb S f x y) (e : Climb S f y z) :
    ∃ p : Path x z, (∀ t, p t ∈ S) ∧ Monotone (f ∘ p) ∧ y ∈ Set.range p := by
  obtain ⟨p,m,a⟩ := d
  obtain ⟨q,n,b⟩ := e
  refine ⟨p.trans q,?_,?_,?_⟩
  · intro t
    rw [Path.trans_apply]
    split
    · exact m _
    · exact n _
  · intro i j ij
    have le : (i : ℝ) ≤ j := ij
    simp only [Function.comp_apply,Path.trans_apply]
    split <;> split
    · apply a (show (⟨2 * i.val,_⟩ : I) ≤ ⟨2 * j.val,_⟩ from
        mul_le_mul_of_nonneg_left le zero_le_two)
    · refine le_trans (b:=f y) ?_ ?_
      · conv_rhs => rw [← p.target]
        exact a (unitInterval.le_one _)
      · conv_lhs => rw [← q.source]
        exact b (unitInterval.nonneg _)
    · next li lj => exact (li (le.trans lj)).elim
    · apply b (show (⟨2 * i.val - 1,_⟩ : I) ≤ ⟨2 * j.val - 1,_⟩ from
        sub_le_sub_right (mul_le_mul_of_nonneg_left le zero_le_two) _)
  · rw [Path.trans_range]
    exact .inl ⟨1,p.target⟩

theorem trans (d : Climb S f x y) (e : Climb S f y z) : Climb S f x z := by
  obtain ⟨p,m,h,_⟩ := d.through e
  exact ⟨p,m,h⟩

theorem line {x y : ℝ} (le : x ≤ y) : Climb (Set.uIcc x y) id x y := by
  let p : Path x y := {
    toFun := fun t => x+(y-x)*t.val
    continuous_toFun := by fun_prop
    source' := by simp
    target' := by simp }
  have m : Monotone p := fun i j h => add_le_add_right
    (mul_le_mul_of_nonneg_left (show (i:ℝ) ≤ j from h) (sub_nonneg.mpr le)) _
  refine ⟨p,fun t => ?_,m⟩
  rw [Set.uIcc_of_le le]
  exact ⟨by simpa using m (show (0:I) ≤ t from t.2.1),by simpa using m (show t ≤ (1:I) from t.2.2)⟩

end Climb

end Voronoi.Log
