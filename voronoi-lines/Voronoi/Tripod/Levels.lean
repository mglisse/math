import Voronoi.Tripod.Turns

/-!
# What survives one level below the measured turn
-/

namespace Voronoi.Tripod

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {depth₀ : ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y z : S.label}
variable {N O Z X Y U : R3} {d θ τ ε δ σ A B C D T K R ρ κ η J L : ℝ}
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
variable {β₁ : Type} {q : Finset S.label → β₁} {a₁ : Tape.Plan s I β₁} {x₀ y₀ z₀ : I}
variable {α₁ ε₁ ε₂ γ₁ γ₂ ξ₁ t₁ t₂ : ℝ} {hard : Prop}

variable {ι : Type} {M : ℕ} {E₀ : Finset (ι × ι)} {L₁ : ι → S.label} {name : ι × ι → β₁}
variable {ref : ι → I} {r₀ : Fin h → ι × ι → I} {V₀ : Finset (ι × ι)} {u v : Fin h}
variable {a₀ c₀ : ι × ι} {o₀ : Suffix.Role}
variable {w : Fin h} {l₁ l₂ : Fin h → ℝ}
open Rail Timeline
variable {A₀ : ℤ} {Q₁ : Finset S.label → R3} {r : Finset S.label → β₁}
variable {a : Bool → Finset S.label → Iris.Tag g}
open Departure
open Iris
variable {d₀ : Pupil.Team s I b ε n m L₀ g Q₁ r a}

theorem Turn.gap (t : Turn s c e i j) (v : Turn s c e k l)
    (d₀ : Grid f I Q₁ g m) (gap : Space m) (mi : i ∈ I) (ml : l ∈ I)
    (u : time I f l < time I f i) :
    Vane.rate * Kite.angle f e c i ≤ Kite.angle f e c k := by
  have a := mul_le_mul_of_nonneg_left t.high Vane.positive.le
  have b := (mul_le_mul_of_nonneg_right gap.gaps (tp f (d₀.mem mi)).le).trans
    (d₀.split mi ml ((later ml mi).mp u)).le
  linarith only [v.low,a,b,tp f (d₀.mem ml)]

theorem Turn.tilt (t : Turn s c e i j) (d₀ : Grid f I Q₁ g m) (gap : Space m)
    (mj : j ∈ I) (mk : k ∈ I)
    (u : time I f j < time I f k) (v : θ ≤ 10^45*theta f k) :
    100 * θ ≤ accuracy*Kite.angle f e c i := by
  have x := mul_le_mul_of_nonneg_right gap.frame (tp f (d₀.mem mk)).le
  have y := mul_le_mul_of_nonneg_left (x.trans (d₀.split mk mj ((later mj mk).mp u)).le)
    accurate.le
  rw [←mul_assoc,af] at y
  linarith only [v,y,tp f (d₀.mem mk),mul_le_mul_of_nonneg_left t.low accurate.le]

theorem Turn.arrive (t : Turn s c e i j) (d₀ : Grid f I Q₁ g m) (g₀ : Tools p)
    (mj : j ∈ I) (mk : k ∈ I) (ml : l ∈ I)
    (u : time I f j < time I f k) (v : theta f l ≤ 1000*theta f k)
    (y : Kite.angle f e c l ≤ 10^45*theta f k) :
    Voyage.Large s (Kite.angle f e c i) l ∧
      delta f e i l ≤ 2*Kite.angle f e c i := by
  have a := d₀.next mj mk u
  have b := tp f (d₀.mem mk)
  refine ⟨Tripod.far s g₀ (d₀.mem ml) .stable ?_,?_⟩
  · change theta f l ≤ _
    linarith only [v,a,b,t.low]
  linarith only [a,b,t.low,y,triangle f e c i l]

end
end Voronoi.Tripod
