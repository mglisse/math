import Voronoi.Wing.Seen

/-!
# The same minimum must work at one of the two outer rows
-/

namespace Voronoi.Wing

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

variable (t : Pattern z E L r M b l a e strong G A B C D)
variable (y : Clean z L r e G A C D)
include t y

theorem both (u : Fin h) (k : Fin n ↪o Fin h) (m : Arena.count χ ≤ n)
    (left : ∀ j, 10^40*z.price (r u C).val ≤ accuracy*z.far (r (k j) A).val)
    (right : ∀ j, 10^40*z.price (r u C).val ≤ accuracy*z.far (r (k j) D).val) : False := by
  have p := t.fork
  apply Arena.test (t.advice.sub k) (t.sign e) m (origin t.toScreen p.c u)
    (a:=label L e A) (b:=label L (!e) C) (c:=label L e C) (d:=label L (!e) D)
    p.left p.diff (t.colors p.a p.c u e) (t.colors p.c p.d u (!e))
    (t.hit p.c u e).ne_color (framed (t.sub k))
  · exact fun j => ⟨p.ac_le _,y.middle _,p.cd_le _⟩
  · intro j
    have q := seen t.toScreen p.c p.a p.ac.symm (left j)
    rw [Bool.not_not,show label L (!e) A = label L (!e) C from congrArg L p.ac] at q
    exact q
  intro j
  have q := seen t.toScreen p.c p.d p.cd (right j)
  rw [←show label L e C = label L e D from congrArg L p.cd] at q
  exact q

end
end Voronoi.Wing
