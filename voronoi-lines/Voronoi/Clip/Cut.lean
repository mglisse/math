import Voronoi.Clip.Node

/-!
# A distinct cell for each row whose observed chord is short enough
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

theorem clip (d : Merger.Rows s I g U₀ rep) (mi : i ∈ I)
    (p : 0 < R) (a : R ≤ Merger.scale s (rep i)) (l : f.len i ≤ 10^108*R) :
    ∃ F, Piece s rep i R F := by
  by_cases z : Merger.scale s (rep i) ≤ 10^108*R
  · exact ⟨_,le_rfl,d.inside mi,a,z⟩
  let t := Ticks.tick (10^108*R)
  have h : f.last i ≤ t := Ticks.mono (f.pl (d.valid mi)) l
  have v : t < Model.lower (S:=S) i := by
    refine Ticks.low ?_ (mul_pos (by norm_num) p)
    rw [←s.lo (d.valid mi)]
    exact (not_le.mp z).trans_le (d.small _ mi)
  have y := s.band (d.valid mi) h (by have := s.order (d.valid mi); omega)
  have up : (s.cell i t).radius ≤ 10^108*R :=
    y.trans_le (Ticks.lower (mul_pos (by norm_num) p))
  refine ⟨_,Node.compare (d.contains mi) (s.contains i t) ?_,s.nested _ h,?_,up⟩
  · exact s.net.f.strict.le_iff_le.mp (up.trans (not_le.mp z).le)
  rw [y]
  have r := Ticks.upper (10^108*R)
  rw [Ticks.succ] at r
  change _ ≤ Ticks.pow16 (Ticks.tick (10^108*R))
  linarith only [p,r]

end
end Voronoi.Clip
