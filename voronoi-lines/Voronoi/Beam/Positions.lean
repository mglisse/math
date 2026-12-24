import Voronoi.Beam.Pair

/-!
# How a change of band separates the fine cells
-/

namespace Voronoi.Beam

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y z : S.label}
variable {N O Z X Y U : R3} {d r c θ τ ε δ σ A B C D E T K M R ρ κ η J L : ℝ}
variable {n l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ}
variable {a t : Finset S.label → ℝ} {I : Finset (Finset S.label)}
open Breadth Paths ShortPairs
variable {e e' : Bool} {B₁ B₂ : Site R3} {D₀ : R3} {α β γ : ℝ}
open Tickets
variable {R₀ : Trio (Finset S.label) S.label}
open SpatialTree Voronoi.Plot
variable {p : Plot.Parameters χ} {o : ℤ}
variable {f : Model S p} {g : Canopy.Net R3}
variable {s : Scene f} {j₀ j₁ : ℤ}
variable {w w' : s.Cell → ℕ} {F n₁ n₂ D₁ D₂ : ℕ}
variable {B₀ : Stations.Data S.label} {π : ℕ → ℕ} {M₀ D₃ : ℕ}
variable {q₁ : Finset S.label → s.Cell} {d₁ : Finset S.label → ℝ}
variable {V : Motion χ}
open Plot.Model
local notation "D₀[" i "]" => Model.diam (S:=S) i
variable {E₀ : Finset (S.label × S.label)} {A₀ : Fin n → E₀ → Finset S.label}
variable {r₀ r₁ : Fin n} {a₀ a₁ : ↥E₀}
open Dial
open Midpoints (motion)

namespace Pair
variable (b : Pair f e i j)
include b

theorem level (s : Scene f) (h : Guard.band S i = Guard.band S j) :
    Model.lower (S:=S) i = Model.lower (S:=S) j := by
  rcases lt_trichotomy (Model.lower (S:=S) i) (Model.lower (S:=S) j) with l|l|l
  · linarith only [s.separated b.mem b.later l,b.symm.same h.symm,S.positive_d _ b.mem]
  · exact l
  linarith only [s.separated b.later b.mem l,b.same h,S.positive_d _ b.later]

theorem fixed (s : Scene f) (h : Guard.band S i = Guard.band S j) : s.fine i = s.fine j := by
  by_contra v
  linarith only [s.apart_fine b.mem b.later v (b.level s h),b.symm.same h.symm,b.shift.1,
    S.positive_d _ b.mem]

theorem apart (h : Guard.band S i ≠ Guard.band S j) :
    S.d i+S.d j ≤ 10*dist (f.pos i) (f.pos j) := by
  rcases lt_or_gt_of_ne h with v|v
  · linarith only [b.gap v,b.shift.2,S.positive_d _ b.mem]
  rw [dist_comm]
  linarith only [b.symm.gap v,b.symm.shift.2,S.positive_d _ b.later]

theorem away (h : Guard.band S i ≠ Guard.band S j) (g : z = f.R.atEnd e i ∨ z = f.R.z i) :
    S.d i+S.d j ≤ 10*dist (S.Q i z) (S.Q j z) := by
  rcases lt_or_gt_of_ne h with v|v
  · rw [dist_comm]
    linarith only [b.gap v,(b.contacts g).2,S.positive_d _ b.mem]
  rw [b.left,b.right] at g
  linarith only [b.symm.gap v,(b.symm.contacts g).2,S.positive_d _ b.later]

theorem band (h : s.fine i ≤ s.fine j) : Guard.band S i = Guard.band S j := by
  by_contra v
  have g : dist (f.pos i) (f.pos j) ≤ 4*(s.fine i).radius :=
    s.within b.mem b.later (s.contains ..) (h.trans (s.contains ..))
  linarith only [g,(s.low b.mem).1,b.apart v,S.positive_d _ b.later,(s.fine i).pos]

theorem equal (h : s.fine i ≤ s.fine j) : s.fine i = s.fine j := b.fixed s (b.band h)

end Pair

end
end Voronoi.Beam
