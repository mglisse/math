import Voronoi.Clip.Cut

/-!
# Packing the clipped cells by centers and radii
-/

namespace Voronoi.Clip

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {depth₀ : ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y z : S.label}
variable {N O Z X Y U : R3} {d θ τ ε δ σ A B C D T K R ρ κ η J L : ℝ}
variable {n l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ}
variable {I : Finset (Finset S.label)}
open Breadth Paths ShortPairs
variable {e e' : Bool} {B₁ B₂ : Site R3} {D₀ : R3} {α β γ : ℝ}
open Tickets
variable {R₀ : Trio (Finset S.label) S.label}
open SpatialTree Voronoi.Plot
variable {p : Plot.Parameters χ} {o : ℤ}
variable {f : Model S p} {g : Canopy.Net R3}
variable {s : Scene f} {j₀ j₁ : ℤ}
open Dial Batch Pointer Scalar
variable {b c : Frame R3} {zone : Zone} {h L₀ K₀ : ℕ}
open Pitch
variable {rep : Finset S.label → Finset S.label} {U₀ : Finset S.label → g.Cell}
variable {F₀ G₀ : s.Cell}

def cost := (Spatial.packing (R3 × ℝ) (10^112)).choose * 2

theorem pack (s : Scene f) (p : 0 < R) (Z : R3) (T₀ : Finset s.Cell)
    (w : ∀ F ∈ T₀, R ≤ F.radius ∧ F.radius ≤ 10^108*R ∧
      dist F.center Z ≤ 10^111*R) : T₀.card ≤ cost := by
  rcases T₀.eq_empty_or_nonempty with h|⟨F,z⟩
  · simp [h]
  refine Node.packing (Spatial.packing (R3 × ℝ) _).choose_spec 2 R p F T₀ ?_ ?_
  · intro G l
    rw [Node.dist_nodes]
    obtain ⟨a,b,c⟩ := w _ z
    obtain ⟨d,e,g⟩ := w _ l
    apply max_le
    · linarith only [c,g,dist_triangle_right G.center F.center Z,p]
    rw [abs_le]
    constructor <;> linarith only [a,b,d,e,p]
  intro U sub card
  obtain ⟨A,x,B,y,v⟩ := one_lt_card.mp (show 1 < U.card by omega)
  linarith only [(w _ (sub x)).1,Node.small v,Spatial.dist_le x y,
    Spatial.nonneg U]

end
end Voronoi.Clip
