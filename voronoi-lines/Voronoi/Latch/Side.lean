import Voronoi.Latch.Test

/-!
# The bracketing observations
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

theorem side (i : Fin h) (g : Valid z L r b l a e B C D v i) :
    Bracket.Side b (l i) (a i) (ang f z.c (r i B).val) (S.L (label L e C)) (S.L (label L e B))
      (point f e (r v D).val) (Bearing.slice (S.L (label L e C)) (normal S (r i B).val
        (label L e B))) (scale z r B D v) (z.sense e) := by
  have x := t.aim t.fork.b i e
  rw [t.pole_eq t.fork.b] at x
  exact g.side (t.mem t.fork.b i) (t.hit t.fork.b i e).left x (close t i v) (room t i v)

theorem gap {i j : Fin h} {A' B' : ι × ι} (x : i < j) (p : A' ∈ E) (q : B' ∈ E) :
    10*ang f z.c (r i A').val ≤ ang f z.c (r j B').val := by
  linarith only [t.gap x p q,(t.entry i p).good.pos]

end
end Voronoi.Latch
