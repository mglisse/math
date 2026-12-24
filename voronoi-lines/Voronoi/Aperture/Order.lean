import Voronoi.Aperture.Aim

/-!
# Comparing two chords that share a single line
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

namespace Screen
variable (t : Screen z E L r M b l a e strong)
include t

theorem ordered (p : C ∈ E) (q : D ∈ E) (i : Fin h) (d : Bool)
    (y : Arena.Advice S b l a (Arena.origins S) G)
    (v : Rim.view b (l i) (a i) S (label L (!d) C) (label L (!d) D))
    (o : Arena.signed (z.sense d) G i (label L (!d) C) ≤
      Arena.signed (z.sense d) G i (label L (!d) D)) :
    angle f (r i C).val ≤ 2*|inner ℝ (pole f d (r i C).val) (S.L (label L (!d) D)).u| := by
  have x := (t.entry i p).reads d
  rw [t.read p] at x
  have u := Bearing.order y (t.sign d) v (t.framed p i (!d)) (t.framed q i (!d))
    (t.cone p i d) o
  have w := mul_nonneg (t.cone p i d).pos.le
    (norm_nonneg ((S.L (label L (!d) D)).u-(S.L (label L (!d) C)).u))
  linarith only [x,u,w,Steering.signed_le (t.sign d)
    (inner ℝ (pole f d (r i C).val) (S.L (label L (!d) D)).u)]

theorem compare (p : C ∈ E) (q : D ∈ E) (i j : Fin h) (d : Bool)
    (g : side d C = side d D)
    (y : Arena.Advice S b l a (Arena.origins S) G)
    (v : Rim.view b (l i) (a i) S (label L (!d) C) (label L (!d) D))
    (o : Arena.signed (z.sense d) G i (label L (!d) C) ≤
      Arena.signed (z.sense d) G i (label L (!d) D)) :
    Pitch.Compared f d (r j D).val (r i C).val := by
  have h := Pitch.reading_bound (t.mem q j) (t.mem p i) (t.incident q p g.symm j i)
  rw [t.site q j (!d)] at h
  exact (t.ordered p q i d y v o).trans (mul_le_mul_of_nonneg_left h (by norm_num))

end Screen

end
end Voronoi.Aperture
