import Voronoi.Latch.Pivot

/-!
# Lower bound at a middle observation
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

theorem lower {i : Fin h} (y : u < i) (q : i < w)
    (p₁ : Valid z L r b l a e B C D v u) (p₂ : Valid z L r b l a e B C D v i)
    (p₃ : Valid z L r b l a e B C D v w) :
    -(10*scale z r B D v) ≤ z.sense e * Voyage.shift f e (r v D).val (r i C).val := by
  rw [Voyage.shift,t.site t.fork.d v e,
    ←show label L e C = label L e D from congrArg L t.fork.cd,t.contact t.fork.c i e]
  have g := t.aim t.fork.c i e
  rw [t.pole_eq t.fork.c] at g
  have x := pivot t x₁ i
  exact p₂.lower (t.mem t.fork.c i) (t.hit t.fork.c i e).left t.fork.right.symm
    g x.1 (offset t v) x.2 (side t u p₁) (side t w p₃)
    (gap t y t.fork.b t.fork.c) (gap t q t.fork.c t.fork.b)

end
end Voronoi.Latch
