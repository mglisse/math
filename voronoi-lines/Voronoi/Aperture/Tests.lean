import Voronoi.Aperture.Regular
import Voronoi.Merger.Tests
import Voronoi.Tripod.Bound

/-!
# From a single geometric exclusion to the triple bound
-/

namespace Voronoi.Aperture

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {depth₀ : ℕ}
variable {S : Sample R3 χ} {i j k : Finset S.label} {x y : S.label}
variable {N O Z X Y U : R3} {d θ τ ε δ σ T K R ρ κ η J : ℝ}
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
open Ledge Endpoint Departure Pitch Timeline
variable {ι : Type} {M : ℕ} {E V : Finset (ι × ι)} {L : ι → S.label}
variable {r : Fin h → ι × ι → I} {u v w : Fin h} {l a : Fin h → ℝ}
variable {z : Setup f} {A B C D : ι × ι} {G : Fin h → S.label → ℝ}
variable {strong : Bool}

theorem scalar (g₀ : Brace.Tools p) (x : Excludes χ n) (r : ℕ) :
    Merger.ScalarTests p r := by
  let h := max (Hinge.length χ) (Hinge.steps (Ledge.length (length n)))
  let B₀ := max (Hinge.rate χ) (Hinge.cost Hinge.boxesCount (price n Joint.copies))
  exact ⟨1,120,h,fun _ => B₀,Agreement.Bound.const _,
    Hinge.scalar g₀.toTools (le_max_left ..) (le_max_left ..),
    Ledge.scalar_bound g₀ (bound x _) (le_max_right ..) (le_max_right ..) 1⟩

theorem angular (g₀ : Brace.Tools p) (x : Excludes χ n) (r : ℕ) :
    Merger.AngularTests p r := by
  obtain ⟨m,_,d⟩ := Brace.enough 1
  let h := max (Tripod.steps χ) (2*Ledge.length (length n)+4)
  let B₀ := max (Tripod.cost χ) (price n (Joint.copies*Clip.cost)*2)
  exact ⟨m,h,fun _ => B₀,Agreement.Bound.const _,
    Tripod.angular g₀.toTools d.toSpace (le_max_left ..) (le_max_left ..),
    Ledge.angular_bound g₀ d (bound x _) (le_max_right ..) (le_max_right ..)⟩

theorem triples (x : Excludes χ n) (r : ℕ) :
    Guard.Bound (χ:=χ) Needle.Three (Agreement.Bound r) := by
  apply Merger.sufficient
  intro P _
  obtain ⟨p,h,g₀⟩ := Brace.prepare P
  exact ⟨p,h,scalar g₀ x r,angular g₀ x r⟩

end
end Voronoi.Aperture
