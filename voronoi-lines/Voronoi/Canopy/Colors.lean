import Voronoi.Canopy.Net
import Voronoi.Sight.Select

/-!
# Coloring all the cells at the same height
-/

namespace Voronoi.Canopy

open Finset SpatialTree Exponent Exponent.Count Exponent.Spatial
open scoped Classical
noncomputable section

variable {E ι : Type} [MetricSpace E] {S : Finset E} {x y z : E}
variable {a b i j k l : ℤ} {D B h n m t u : ℕ} {K : ℝ}
variable {I J : Finset ι} {g : Net E} {s t' : ι} {p q : ι → E} {w v : ι → ℤ}

def Near (A B : g.Cell) (K : ℝ) :=
  A.height = B.height ∧ dist B A ≤ K*A.radius

theorem Near.symm {A B : g.Cell} (u : Near A B K) : Near B A K := by
  obtain ⟨eq,d⟩ := u
  exact ⟨eq.symm,by rw [dist_comm,Node.radius,←eq]; exact d⟩

theorem palette (g : Net E) (p : Packing (E × ℝ) K D) :
    ∃ c : g.Cell → ℕ, (∀ A, c A < D*2+1) ∧
      ∀ A B, A.height = B.height → A ≠ B → c A = c B → K*A.radius < dist A.center B.center := by
  have small (A : g.Cell) (_ : A ∈ univ) :
      (univ.filter (fun B => Near A B K)).card ≤ D*2 := by
    let T := univ.filter (fun B => Near A B K)
    have h {B} (m : B ∈ T) := (mem_filter.mp m).2
    have d : Anchors.Separate T A.radius := by
      intro B m C n b
      exact Node.apart (h m).1.le (h n).1.le b
    exact d.local_count (Node.packing p) A.pos A Subset.rfl (fun _ m => (h m).2)
  obtain ⟨c,b,a⟩ := Grouping.color (fun A B : g.Cell => Near A B K)
    (fun _ _ h => h.symm) small (Subset.rfl : univ ⊆ univ)
  refine ⟨c,fun A => b _ (mem_univ A),?_⟩
  intro A B e ne u
  have t : A.radius = B.radius := congrArg g.f.scale e
  apply lt_of_not_ge
  intro le
  exact a _ (mem_univ A) _ (mem_univ B) ne u ⟨e,by
    rw [dist_comm,Node.dist_nodes,t,sub_self,abs_zero,max_eq_left dist_nonneg,←t]
    exact le⟩

def Apart (I : Finset ι) (g : Net E) (p : ι → E) (w : ι → ℤ) (K : ℝ) :=
  ∀ s ∈ I, ∀ t ∈ I, w s = w t → g.cell (p s) (w s) ≠ g.cell (p t) (w t) →
    (K-4)*Ticks.pow16 (w s) < dist (p s) (p t)

theorem Apart.sub (c : Apart I g p w K) (j : J ⊆ I) : Apart J g p w K :=
  fun _ m _ n => c _ (j m) _ (j n)

theorem colors (a : Packing (E × ℝ) K D)
    (m : ∀ s ∈ I, p s ∈ g.S) (n : ∀ s ∈ I, g.Within (w s)) :
    Sight.Select I (D*2+1) (fun J => Apart J g p w K) := by
  obtain ⟨c,b,h⟩ := palette g a
  let f s := c (g.cell (p s) (w s))
  have sz : (I.image f).card ≤ D*2+1 := by
    rw [←card_range (D*2+1)]
    exact card_le_card (image_subset_iff.mpr (fun _ _ => mem_range.mpr (b _)))
  apply Sight.select sz
  intro J j _ same s x t y e u
  let A := g.cell (p s) (w s)
  let B := g.cell (p t) (w t)
  have h₀ : A.height = B.height := congrArg g.height e
  have v := h A B h₀ u (same s x t y)
  have l := g.near (m _ (j x)) (n _ (j x))
  have r := g.near (m _ (j y)) (n _ (j y))
  have z : A.radius = Ticks.pow16 (w s) := g.level (n _ (j x)) _
  rw [z] at v
  change dist A.center (p s) ≤ _ at l
  change dist B.center (p t) ≤ _ at r
  rw [←e] at r
  linarith only [v,l,r,dist_triangle A.center (p s) B.center,
    dist_triangle_right (p s) B.center (p t)]

end
end Voronoi.Canopy
