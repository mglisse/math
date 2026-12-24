import Voronoi.Brace.Price

/-!
# From the angular budget to a usable short observation
-/

namespace Voronoi.Brace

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
open Departure Pitch Iris
variable {rep : Finset S.label → Finset S.label} {U₀ : Finset S.label → g.Cell}
variable {Q₁ : Finset S.label → R3} {a : Bool → Finset S.label → Tag g}

structure Valid (s : Scene f) (rep : Finset S.label → Finset S.label)
    (c : Frame R3) (i : Finset S.label) : Prop where
  fixed : Fixed f i (ang f c i)
  space : Wide (Merger.scale s (rep i)) (S.r i*ang f c i)

theorem valid (d : Merger.Rows s I g U₀ rep) (h : Batch.Data f I .stable n)
    (mi : i ∈ I) (v : ang f c i ≤ 10^42*theta f i)
    (z : Wide (Merger.scale s (rep i)) (S.r i*ang f c i)) : Valid s rep c i := by
  refine ⟨⟨⟨?_,?_⟩,h.mem mi,h.here _ mi⟩,z⟩
  · rw [Pointer.angle,←mul_div_assoc,div_le_iff₀ (S.positive_r _ (h.mem mi))]
    linarith only [z.free (s.fine _).pos,d.length mi,f.pl (h.mem mi)]
  linarith only [v,tp f (h.mem mi)]

theorem own (d : Merger.Rows s I g U₀ rep) (g₀ : Tools p) (mi : i ∈ I)
    (u : theta f i ≤ 10^21*α) :
    Wide (Merger.scale s (rep i)) (S.r i*α) :=
  wide s g₀ (d.valid mi) .stable
    (by linarith only [d.limit mi,S.positive_d _ (d.valid mi)]) u

end
end Voronoi.Brace
