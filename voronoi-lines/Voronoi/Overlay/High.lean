import Voronoi.Overlay.Low

/-!
# Large annuli are measured by the outer coordinate
-/

namespace Voronoi.Overlay

open Finset Exponent Exponent.Count Timeline
open scoped Classical
noncomputable section

variable {α β E F : Type} [Fintype α] [LinearOrder α]
variable {M N : Finset (Finset α)} {H : Finset (α × α)}
variable {i j : Finset α} {e : α × α} {m n b c d L C q : ℕ} {K R J a : ℝ}
variable {u : Finset α → E} {v : Finset α → F}

theorem left {x y : ℝ} (p : y < R) (q : R ≤ max x y) : max x y = x := by
  rcases le_total y x with h|h
  · exact max_eq_left h
  rw [max_eq_right h] at q
  exact (p.not_ge q).elim

omit [Fintype α] in
theorem larger [MetricSpace E] [MetricSpace F] {A : Annuli b K}
    (cap : ∀ i j, dist (v i) (v j) < R) (hi : ∀ t, R ≤ A.lo t)
    (p : A.record (occurrences M) (fun j => (u j,v j)) i e.1 e.2) :
    A.record (occurrences M) u i e.1 e.2 := by
  obtain ⟨⟨j,r,h⟩,s⟩ := p
  refine ⟨⟨j,r,(le_max_left ..).trans h⟩,?_⟩
  intro k
  obtain ⟨x,y,t⟩ := s k
  have w : dist (u x,v x) (u i,v i) = dist (u x) (u i) :=
    left (cap x i) ((hi k).trans t.1)
  exact ⟨x,y,by rw [←w]; exact t⟩

end
end Voronoi.Overlay
