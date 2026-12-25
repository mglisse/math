import Voronoi.TrailCost.Offer
import Voronoi.Climb.Initial

/-!
# The orientation chosen for the short pair in the lists
-/

namespace Voronoi.PlotLists

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder Breadth Paths SpatialTree Tier Plot Tickets
open scoped Classical
noncomputable section

variable {d n m b h L J k q j F N : ℕ} {S : Sample R3 (some d)}
variable {C K G H R c ε η δ : ℝ} {a a' : ℕ → ℕ} {e : Bool} {i i' : Finset S.label}
variable {p : Plot.Parameters (some d)} {f : Plot.Model S p} {s : Plot.Scene f}
variable {w w' : s.Cell → ℕ} {u v r : Finset S.label → s.Cell} {D₁ : Finset S.label → ℝ}

def sign (s : Scene f) (_ _ : S.label) := s.signed.sense false

theorem brief (a : Climb.Path s r D₁) (m : i ∈ S.M) :
    TrailRows.Brief S f.a D₁ s.signed.frame (sign s) i (f.R.x i) (f.R.y i) := by
  refine ⟨⟨(f.chord m).hit,f.origin m,(f.over_height m).trans (a.fine _ m),a.large _ m,?_,
    s.signed.sign _ m false,Climb.tiny f m false⟩,(f.chord m).short⟩
  exact (Climb.square f m).trans (pow_le_pow_left₀
    (div_pos (S.positive_d _ m) (by norm_num)).le (a.fine _ m) _)

theorem entry (s : Scene f) (m : i ∈ S.M) :
    TwoScales.Entry S i (f.R.x i) (f.R.y i) 32
      (Tilted.scale S i (f.R.x i) (f.R.y i)) (s.bottom i) := by
  rw [Tilted.scale,if_pos (f.chord m).short]
  refine ⟨(f.chord m).hit,le_rfl,?_⟩
  rintro _ (rfl | rfl)
  · exact s.short m false
  exact s.short m true

theorem upper (a : Climb.Path s r D₁) (g : u i ≤ r i) (m : i ∈ S.M) :
    D₁ i ≤ 32*(u i).radius := by
  have b : (r i).radius ≤ (u i).radius := s.net.f.strict.monotone (Node.higher g)
  linarith only [b,(a.close _ m false).2.1,(u i).pos]

end
end Voronoi.PlotLists
