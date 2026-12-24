import Voronoi.Slide.Metric

/-!
# One inner annulus controls both contacts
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

theorem first (mi : i ∈ S.M) (mx : x ∈ i) (h : 0 < A)
    (u : dist (s.fine i) Z₀ ∈ Set.Icc A B) :
    dist (S.Q i x) Z₀.center ≤ 10^23*B := by
  have a : dist (s.fine i).center (f.pos i) ≤ 2*(s.fine i).radius := s.near mi (s.contains ..)
  have w : dist (S.Q i x) (f.pos i) ≤ S.d i :=
    (S.s.mark _ mi).spread _ mx _ (Dial.role f mi false)
  have z := u.2
  rw [Node.dist_nodes,max_le_iff] at z
  linarith only [w,a,z.1,(Horizon.small h u).1,(s.low mi).2,h,u.1,u.2,
    dist_triangle_right (S.Q i x) (s.fine i).center (f.pos i),
    dist_triangle (S.Q i x) (s.fine i).center Z₀.center]

theorem band (b : Beam.Pair f e i j) (y : x = f.R.atEnd e i ∨ x = f.R.z i)
    (h : 0 < A) (u : dist (s.fine i) Z₀ ∈ Set.Icc A B)
    (v : dist (s.fine j) Z₀ ∈ Set.Icc C D) (p : 10^30*B ≤ C) :
    dist (S.Q j x) Z₀.center ∈ Set.Icc (C/100) (100*D) := by
  have z := h.trans_le (u.1.trans u.2)
  have g : s.fine i ≠ s.fine j := by
    intro w
    rw [←w] at v
    linarith only [z,p,u.2,v.1]
  obtain ⟨l,r⟩ := motion s b g y
  have a := first b.mem (b.first.hit.mem_of y) h u
  constructor
  · linarith only [z,p,l,u.2,v.1,a,
      dist_triangle_left (s.fine j) Z₀ (s.fine i),
      dist_triangle_right (S.Q i x) (S.Q j x) Z₀.center]
  linarith only [z,p,r,u.2,v.1,v.2,a,
    dist_triangle_right (s.fine i) (s.fine j) Z₀,
    dist_triangle_left (S.Q j x) Z₀.center (S.Q i x)]

end
end Voronoi.Slide
