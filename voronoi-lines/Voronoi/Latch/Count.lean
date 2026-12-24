import Voronoi.Latch.Distance

/-!
# Two middle observations contradict the separation estimate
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

theorem exclude {i j : Fin h} (y : u < i) (q : i < j) (d : j < w)
    (p₁ : Valid z L r b l a e B C D v u) (p₂ : Valid z L r b l a e B C D v i)
    (p₃ : Valid z L r b l a e B C D v j) (p₄ : Valid z L r b l a e B C D v w) : False := by
  have x := t.entry v t.fork.d
  have g : z.price (r i C).val + z.price (r j C).val ≤
      10^9*dist (point f e (r i C).val) (point f e (r j C).val) :=
    Pitch.separation (t.entry i t.fork.c).good (t.entry j t.fork.c).good
      (t.row t.fork.c i j) t.caps (t.gap q t.fork.c t.fork.c)
      ((t.mode i _ t.fork.c).2 rfl).1 ((t.mode j _ t.fork.c).2 rfl).1 e
  have s := dist_triangle_right (point f e (r i C).val) (point f e (r j C).val)
    (point f e (r v D).val)
  linarith only [s,g,x.pos,x₁.gap x i,x₁.gap x j,
    distance t x₁ y (q.trans d) p₁ p₂ p₄,distance t x₁ (y.trans q) d p₁ p₃ p₄]

end
end Voronoi.Latch
