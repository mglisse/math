import Voronoi.Wing.Distance

/-!
# The three offsets in a four-line test
-/

namespace Voronoi.Wing

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {depth₀ : ℕ}
variable {S : Sample R3 χ} {i j k : Finset S.label} {x y : S.label}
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

theorem seen (t : Screen z E L r M b l a e strong)
    (p : C ∈ E) (q : D ∈ E) (g : side d C = side d D)
    (h : 10^40*z.price (r u C).val ≤ accuracy*z.far (r v D).val) :
    Arena.Seen S b (l v) (a v) (point f e (r u C).val)
      (label L e D) (label L (!e) D) (label L (!d) C) := by
  have x := t.aim q v e
  rw [t.pole_eq q] at x
  have y := outside (t.entry u p) (t.entry v q) e d (t.joined p q g u v) h
  have w := other (t.entry u p) e (!d) h
  rw [t.site p] at w
  exact Arena.seen (t.hit q v e) x (by rw [←t.contact q]; exact y e)
    (by rw [←t.contact q]; exact y (!e)) w

theorem origin (t : Screen z E L r M b l a e strong) (p : C ∈ E) (u : Fin h) :
    point f e (r u C).val ∈ Arena.origins S := Arena.origin (t.mem p u) _

theorem framed (t : Pattern z E L r M b l a e strong G A B C D)
    (i : Fin h) (x : S.label) (q : x ∈ ({label L e A,label L (!e) C,
      label L e C,label L (!e) D} : Finset S.label)) :
    Arena.Framed b (l i) (S.L x) := by
  simp only [mem_insert,mem_singleton] at q
  rcases q with rfl|rfl|rfl|rfl
  · exact t.framed t.fork.a i e
  · exact t.framed t.fork.c i (!e)
  · exact t.framed t.fork.c i e
  exact t.framed t.fork.d i (!e)

end
end Voronoi.Wing
