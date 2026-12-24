import Voronoi.Clip.Price

/-!
# All eligible short observations together use only boundedly many names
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
variable {ι : Type} {V : Finset ι} {r : ι → Finset S.label}

theorem join (d : Merger.Rows s I g U₀ rep) (p : 0 < R)
    (mem : ∀ a ∈ V, r a ∈ I)
    (same : ∀ A ∈ V, ∀ B ∈ V, f.R.short (r A) = f.R.short (r B))
    (cross : ∀ A ∈ V, ∀ B ∈ V, Iris.cube g f (r A) ≤ U₀ (rep (r B)))
    (scale : ∀ A ∈ V, R ≤ Merger.scale s (rep (r A)))
    (len : ∀ A ∈ V, f.len (r A) ≤ 10^108*R)
    (near : ∀ A ∈ V, dist (f.pos (r A)) Z ≤ 10^110*R) :
    (V.image fun A => rep (r A)).card ≤ cost := by
  letI : Nonempty s.Cell := ⟨s.leaf ∅⟩
  choose! F h using fun A a => clip d (mem A a) p (scale A a) (len A a)
  have w : Knows V F (fun A => rep (r A)) := by
    intro A a B b e
    exact Piece.distinct d (mem _ a) (mem _ b) (same _ a _ b)
      (cross _ a _ b) (cross _ b _ a) (h _ a) (e.symm ▸ h _ b)
  refine w.card.trans (pack s p Z _ ?_)
  intro G y
  obtain ⟨A,a,rfl⟩ := mem_image.mp y
  have t := h _ a
  exact ⟨t.low,t.high,by
    linarith only [t.near (d.valid (mem _ a)),t.high,near _ a,p,
      dist_triangle (F A).center (f.pos (r A)) Z]⟩

end
end Voronoi.Clip
