import Voronoi.Sentry.Short

/-!
# The fine nodes and both contacts move comparable distances
-/

namespace Voronoi.Slide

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
open Sentry Horizon
variable {Z₀ : s.Cell}

theorem compare (s : Scene f) (b : Beam.Pair f e i j)
    (h : s.fine i ≠ s.fine j) :
    S.d i+S.d j ≤ 20*dist (s.fine i) (s.fine j) ∧
    dist (s.fine i) (s.fine j) ≤ 3*(S.d i+S.d j) := by
  have t := b.apart (fun v => h (b.fixed s v))
  have a : dist (s.fine i).center (f.pos i) ≤ 2*(s.fine i).radius :=
    s.near b.mem (s.contains ..)
  have w : dist (s.fine j).center (f.pos j) ≤ 2*(s.fine j).radius :=
    s.near b.later (s.contains ..)
  have l := (s.low b.mem).1
  have r := (s.low b.later).1
  have u := (s.fine i).pos
  have v := (s.fine j).pos
  rw [Node.dist_nodes]
  constructor
  · have g := le_max_left (dist (s.fine i).center (s.fine j).center)
      |(s.fine i).radius-(s.fine j).radius|
    linarith only [a,w,g,t,l,r,u,v,
      dist_triangle_left (f.pos i) (f.pos j) (s.fine i).center,
      dist_triangle (s.fine i).center (s.fine j).center (f.pos j)]
  rw [max_le_iff,abs_le]
  refine ⟨?_,?_,?_⟩
  · linarith only [a,w,l,r,u,v,b.shift.1,
      dist_triangle (s.fine i).center (f.pos i) (s.fine j).center,
      dist_triangle_right (f.pos i) (s.fine j).center (f.pos j)]
  · linarith only [l,r,u,v]
  linarith only [l,r,u,v]

theorem motion (s : Scene f) (b : Beam.Pair f e i j)
    (h : s.fine i ≠ s.fine j) (y : x = f.R.atEnd e i ∨ x = f.R.z i) :
    dist (s.fine i) (s.fine j) ≤ 30*dist (S.Q i x) (S.Q j x) ∧
    dist (S.Q i x) (S.Q j x) ≤ 20*dist (s.fine i) (s.fine j) := by
  obtain ⟨u,v⟩ := compare s b h
  have r := (b.contacts y).1
  rw [dist_comm] at r
  exact ⟨by linarith only [v,b.away (fun t => h (b.fixed s t)) y],r.trans u⟩

end
end Voronoi.Slide
