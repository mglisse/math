import Voronoi.SpotBands.Pick

/-!
# Only a bounded number of cells can meet the inner ball
-/

namespace Voronoi.SpotBands

open Finset Exponent Exponent.Spatial Exponent.Count Anchors Orders.Space
open scoped Classical
noncomputable section

variable {E α ι : Type} [MetricSpace E] {S : Finset E}
variable {f : Anchors.Grid S} {x y z : E} {t s D b C h m : ℕ}
variable {w : E → ℕ} {u : ι → E} {flags : ℕ → E → Bool}
variable {G : ℝ} {A : α × α → Finset ι} {U : Finset (α × α)}
variable {a : s < 4} {r R : ℝ} {T : Finset ι} {V : ι → Finset E}

def Cross (V : ι → Finset E) (y : E) (r : ℝ) (i : ι) :=
  (∃ x ∈ V i, dist x y ≤ r) ∧ (∃ x ∈ V i, 5*r < dist x y)

theorem near (f : Anchors.Grid S) (a : s < 4) (flags : ℕ → E → Bool)
    (pk : Packing E (16^4+2) D) (p : 0 < r) (y : E) :
    ∃ t, ((S.filter fun x => dist x y ≤ r).image ((Spots.parts f a flags).point t)).card ≤ D*2 ∧
      ∀ x ∈ S, ∀ z ∈ S, (Spots.parts f a flags).point t x = (Spots.parts f a flags).point t z →
        dist x z ≤ 4*r := by
  obtain ⟨t,l,v⟩ := pick f a p
  refine ⟨2*t,?_,?_⟩
  · have c := Spots.grid_count f pk (Spots.layer 4 s t) y
      (filter_subset (fun x => dist x y ≤ r) S)
      (fun _ m => (mem_filter.mp m).2.trans l)
    have g : (Spots.parts f a flags).point (2*t) =
        (fun x : E => (x,false)) ∘ f.point (Spots.layer 4 s t) :=
      funext fun _ => SpotGrid.even ..
    rw [g,← image_image]
    exact card_image_le.trans c
  intro x m z n h
  rw [SpotGrid.even,SpotGrid.even] at h
  exact v x m z n (congrArg Prod.fst h)

end
end Voronoi.SpotBands
