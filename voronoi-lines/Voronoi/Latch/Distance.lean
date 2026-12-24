import Voronoi.Latch.Bound

/-!
# Both middle observations approach the fixed contact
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

variable (t : Pattern z E L r M b l a e true G A B C D)
include t
variable (x₁ : Wing.Small z r C (r v D).val)
include x₁

theorem distance {i : Fin h} (y : u < i) (q : i < w)
    (p₁ : Valid z L r b l a e B C D v u) (p₂ : Valid z L r b l a e B C D v i)
    (p₃ : Valid z L r b l a e B C D v w) :
    dist (point f e (r i C).val) (point f e (r v D).val) ≤
      10^44*z.size (r v D).val := by
  rw [←Clasp.signed (t.incident t.fork.d t.fork.c t.fork.cd.symm v i) (t.sign e),abs_le]
  have x := (t.joined t.fork.c t.fork.d t.fork.cd i v).back
  constructor <;> linarith only [x,lower t x₁ y q p₁ p₂ p₃,small z r B D v,
    (t.entry v t.fork.d).pos]

end
end Voronoi.Latch
