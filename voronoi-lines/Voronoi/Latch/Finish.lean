import Voronoi.Latch.Count

/-!
# The two short graph tests and the resulting triple bound
-/

namespace Voronoi.Latch

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {depth₀ : ℕ}
variable {S : Sample R3 χ} {i j k : Finset S.label} {x : S.label}
variable {N O Z X Y U : R3} {θ τ ε δ σ T K R ρ κ η J : ℝ}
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
open Aperture
variable {d : Bool}
variable {v₁ v₂ v₃ : Fin h}

theorem last (χ : Option ℕ) : Wing.Last χ := by
  intro S p f z ι E L I h r M b l a e G A B C D t s v x₁
  obtain ⟨k,g⟩ := tests t v s
  exact exclude t x₁ (k.strictMono (by decide : (0 : Fin 4) < 1))
    (k.strictMono (by decide : (1 : Fin 4) < 2)) (k.strictMono (by decide : (2 : Fin 4) < 3))
    (g 0) (g 1) (g 2) (g 3)

theorem triples (χ : Option ℕ) (r : ℕ) :
    Guard.Bound (χ:=χ) Needle.Three (Agreement.Bound r) :=
  Wing.triples (last χ) r

end
end Voronoi.Latch
