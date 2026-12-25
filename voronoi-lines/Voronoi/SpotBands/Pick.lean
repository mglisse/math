import Voronoi.SpotGrid.Ranks

/-!
# Choosing cells for the boundary of a ball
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

/-- Each cell has diameter at most four times the chosen radius. The
first level consists of singletons, even for arbitrarily small radii. -/
theorem pick (f : Anchors.Grid S) (a : s < 4) (p : 0 < r) :
    ∃ t, r ≤ 16^4*f.scale (Spots.layer 4 s t) ∧
      ∀ x ∈ S, ∀ y ∈ S, f.point (Spots.layer 4 s t) x = f.point (Spots.layer 4 s t) y →
        dist x y ≤ 4*r := by
  have lim : ∃ t, r < f.scale (Spots.layer 4 s t) := by
    obtain ⟨t,h⟩ := pow_unbounded_of_one_lt (r/f.scale 0) (by norm_num : (1:ℝ) < 16)
    have g := (div_lt_iff₀ (f.pos 0)).mp h
    rw [← Spots.grid_growth,zero_add] at g
    exact ⟨t,g.trans_le (f.grow (Spots.layer_next a t))⟩
  have g := Nat.find_spec lim
  cases h : Nat.find lim with
  | zero =>
    rw [h] at g
    refine ⟨0,by linarith only [g,p],?_⟩
    intro x _ y _ e
    rw [Spots.layer,f.first,f.first] at e
    rw [e,dist_self]
    positivity
  | succ t =>
    rw [h] at g
    refine ⟨t,?_,?_⟩
    · rw [←Spots.grid_growth]
      exact g.le.trans (f.grow (Spots.layer_step a t).2)
    have l := le_of_not_gt (Nat.find_min lim (m:=t) (by omega))
    intro x m y n eq
    have d := f.near (Spots.layer 4 s t) x m
    have b := f.near (Spots.layer 4 s t) y n
    rw [←eq] at b
    linarith only [dist_triangle_left x y (f.point (Spots.layer 4 s t) x),l,d,b]

end
end Voronoi.SpotBands
