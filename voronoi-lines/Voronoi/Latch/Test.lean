import Voronoi.Latch.Scale

/-!
# Four steps regular for both vectors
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

abbrev Valid (z : Setup f) (L : ι → S.label) (r : Fin h → ι × ι → I) (b : Frame R3)
    (l a : Fin h → ℝ) (e : Bool) (B C D : ι × ι) (v i : Fin h) :=
  Bracket.Test b (l i) (a i) (z.sense e) (S.L (label L e C)) (S.L (label L e B))
    (point f e (r v D).val)

variable (t : Pattern z E L r M b l a e true G A B C D)
include t

theorem tests (v : Fin h) (s : 6 ≤ h) :
    ∃ k : Fin 4 ↪o Fin h, ∀ i, Valid z L r b l a e B C D v (k i) := by
  obtain ⟨k,y⟩ := Exposure.suborder ((Bearing.usually t.ready.windows b
    (Watch.perp (S.L (label L e B)) (point f e (r v D).val))).and
    (Bearing.usually t.ready.windows b ((S.L (label L e C)).u-(S.L (label L e B)).u)))
    (show 4+(1+1) ≤ h from s)
  exact ⟨k,fun i => Bracket.test t.advice (t.sign e) (base t v) (t.fork.bc_le (k i))
    (t.framed t.fork.c (k i) e) (t.framed t.fork.b (k i) e) (y i).1 (y i).2⟩

end
end Voronoi.Latch
