import Voronoi.Scopes.Scale

/-!
# Nested cells in space and two logarithmic coordinates
-/

namespace Voronoi.Scopes

open Finset Exponent Exponent.Nearest Precision
open scoped Classical
noncomputable section

variable {ι : Type} {m n K : ℕ} {x y : ℝ} {a b : ℤ}
open Exponent.Spatial Anchors
variable {E : Type} [MetricSpace E] {S : Finset E} {f : Grid S}
variable {X : ι → E} {ρ R : ι → ℝ} {i j : ι} {A : Finset ι} {D : ℕ}

def cell (f : Grid S) (K : ℕ) (X : ι → E) (ρ R : ι → ℝ) (m : ℕ) (i : ι) :=
  ((bin m (ρ i),bin m (R i)),f.point (level f K m (ρ i)) (X i))

theorem same_cell :
    cell f K X ρ R m i = cell f K X ρ R m j ↔
      bin m (ρ i) = bin m (ρ j) ∧ bin m (R i) = bin m (R j) ∧
        f.point (level f K m (ρ i)) (X i) = f.point (level f K m (ρ i)) (X j) := by
  simp only [cell,Prod.mk.injEq]
  exact ⟨fun ⟨⟨a,b⟩,c⟩ => ⟨a,b,by rwa [← level_same f K a] at c⟩,
    fun ⟨a,b,c⟩ => ⟨⟨a,b⟩,by rwa [← level_same f K a]⟩⟩

theorem nested (f : Grid S) (K : ℕ) (X : ι → E) (ρ R : ι → ℝ) : Nested (cell f K X ρ R) := by
  intro m n l i j e
  obtain ⟨a,b,c⟩ := same_cell.mp e
  exact same_cell.mpr ⟨coarse l a,coarse l b,f.coarser (level_mono _ _ l _) c⟩

theorem same_position (g : f.scale 0 ≤ ρ i) (x : X i ∈ S) (y : X j ∈ S)
    (e : cell f K X ρ R m i = cell f K X ρ R m j) :
    dist (X i) (X j) ≤ 64*(ceiling m^(K+1)*ρ i) := by
  let t := level f K m (ρ i)
  have a := f.near t _ x
  rw [(same_cell.mp e).2.2] at a
  linarith only [a,f.near t _ y,high g K m,
    dist_triangle_left (X i) (X j) (f.point t (X j))]

theorem price_bin (p : ∀ i ∈ A, 0 < ρ i)
    (h : ∀ i ∈ A, ∀ j ∈ A, ρ i ≤ ceiling m^K*ρ j) :
    (A.image (fun i => bin m (ρ i))).card ≤ K+1 := by
  rcases A.eq_empty_or_nonempty with l|l
  · simp [l]
  obtain ⟨j,hj,g⟩ := A.exists_min_image (fun i => bin m (ρ i)) l
  let a := bin m (ρ j)
  have sub : A.image (fun i => bin m (ρ i)) ⊆ Icc a (a+K) := by
    intro w b
    obtain ⟨i,hi,rfl⟩ := mem_image.mp b
    exact mem_Icc.mpr ⟨g i hi,bound (p i hi) (h i hi j hj)⟩
  refine (card_le_card sub).trans ?_
  rw [Int.card_Icc]; omega

end
end Voronoi.Scopes
