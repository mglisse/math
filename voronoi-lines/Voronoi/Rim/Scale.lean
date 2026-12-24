import Voronoi.Rim.Levels

/-!
# Recognizing a cell from proximity and a diameter bound
-/

namespace Voronoi.Rim

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {depth₀ : ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y z w : S.label}
variable {N O Z X Y U : R3} {d r c θ τ ε δ σ A B C D E T W K M R ρ κ η J L : ℝ}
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
open Watch Arena Departure
local notation "D₀[" i "]" => Model.diam (S:=S) i
variable {b : Frame R3} {G : Fin n → S.label → ℝ} {a₁ a₂ : Fin n → ℝ}
variable {u v t₀ : Fin n}

theorem scale (mi : i ∈ S.M) (mj : j ∈ S.M)
    (a : f.R.long e i = f.R.long e j) (g : size s j ≤ size s i)
    (l : dist (f.pos i) (f.pos j) ≤ 100 * size s i)
    (d : S.d i ≤ 8000 * size s j) : s.coarse i = s.coarse j := by
  rcases g.eq_or_lt with r|r
  · have z : s.W i = s.W j := by
      rw [size,size,s.basic mi,s.basic mj] at r
      exact Ticks.strict.injective r.symm
    by_contra x
    exact (s.apart mi mj x z).not_ge l
  have t := levels mi mj a r l
  have h := Ticks.jump (Ticks.pos (s.W j)) (S.positive_d _ mi)
    (by norm_num [Ticks.pow16] : (8000:ℝ) ≤ Ticks.pow16 4)
    (by rw [Ticks.exact_level]; unfold Model.diam at t; omega)
  rw [← s.basic mj] at h
  exact (h.not_ge d).elim

theorem same (mi : i ∈ S.M) (mj : j ∈ S.M)
    (a : s.coarse i = s.coarse j) (u : x ∈ i) (v : y ∈ j) :
    dist (S.Q i x) (S.Q j y) ≤ 6*size s i := by
  have b := s.scale mj
  rw [← a] at b
  unfold size
  linarith only [Scene.any f mi u,Scene.any f mj v,
    dist_triangle_right (S.Q i x) (S.Q j y) (f.pos j),
    dist_triangle (S.Q i x) (f.pos i) (f.pos j),s.in_coarse mi mj a,s.scale mi,b]

theorem near (mi : i ∈ S.M) (mj : j ∈ S.M) (u : x ∈ i) (v : y ∈ j)
    (g : size s j ≤ size s i)
    (l : dist (S.Q i x) (S.Q j y) ≤ 90 * size s i) :
    dist (f.pos i) (f.pos j) ≤ 100 * size s i := by
  have a : S.d j ≤ size s i := (s.scale mj).le.trans g
  have b : S.d i ≤ size s i := (s.scale mi).le
  have d := Scene.any f mi u
  rw [dist_comm] at d
  linarith only [d,a,b,l,positive s i,Scene.any f mj v,dist_triangle (f.pos i) (S.Q i x) (f.pos j),
    dist_triangle (S.Q i x) (S.Q j y) (f.pos j)]

end
end Voronoi.Rim
