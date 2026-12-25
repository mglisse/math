import Voronoi.FourthGrid.Annuli

/-!
# The graph test still takes place in the original metric
-/

namespace Voronoi.FourthGrid

open Finset Exponent.Spatial Exponent.Count Endpoint LocalRings Towers Tier
open scoped Classical
noncomputable section

variable {E α ι Z β : Type} [MetricSpace E] {S : Finset E}
variable {a c G K : ℝ} {D L b C h m : ℕ} {x y : E}
variable {A : α × α → Finset ι} {p : α → ι → E}

variable [Nonempty ι]

theorem witnessed {R : Annuli b G} {z : Tag α ι × Tag α ι} (o : 1 ≤ G)
    (h : Witnessed (fun x i => point (p x i)) A R z) :
    Witnessed p A (annuli o R) z := by
  obtain ⟨⟨i,m,a⟩,s⟩ := h
  refine ⟨⟨i,m,fun l => ?_⟩,fun j => ?_⟩
  · have u := pow_le_pow_left₀ dist_nonneg (a l) 4
    unfold lengthAt at u
    rw [fourth] at u
    exact u
  obtain ⟨k,w,d⟩ := s j
  refine ⟨k,w,fun l => ?_⟩
  have v := pow_le_pow_left₀ (R.lo_pos j).le (d l).1 4
  have y := pow_le_pow_left₀ dist_nonneg (d l).2 4
  unfold lengthAt at v y
  rw [fourth] at v y
  exact ⟨v,y⟩

theorem test [LinearOrder ι] [Fintype α] [Fintype ι] (o : 1 ≤ G)
    (h : LocalRings.Geometric p A L b C G) :
    LocalRings.Geometric (fun x i => point (p x i)) A L b C G :=
  fun _ _ _ _ _ _ n s u t => h _ _ _ _ _ n s (ordered o u) (fun z => witnessed o (t z))

end
end Voronoi.FourthGrid
