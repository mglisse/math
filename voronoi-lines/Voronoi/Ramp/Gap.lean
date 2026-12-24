import Voronoi.Ramp.Width

/-!
# Diameter increase between nested coarse cells on a long pair
-/

namespace Voronoi.Ramp

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N O Z X Y U : R3} {d r c θ τ ε δ σ A B C D E T K M R ρ κ η J L : ℝ}
variable {n l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ}
variable {a t : Finset S.label → ℝ} {I : Finset (Finset S.label)}
open Breadth Paths ShortPairs
variable {e e' : Bool} {B₁ B₂ : Site R3} {D₀ : R3} {α β γ : ℝ}
open Tickets
variable {R₀ : Trio (Finset S.label) S.label}
open SpatialTree Voronoi.Plot
variable {p : Plot.Parameters χ} {o : ℤ}
variable {f : Model S p} {b : Frame R3} {g : Canopy.Net R3}
variable {s : Scene f} {j₀ j₁ : ℤ}
variable {w w' : s.Cell → ℕ} {h F n₁ n₂ D₁ D₂ : ℕ}
variable {B₀ : Stations.Data S.label} {π : ℕ → ℕ} {M₀ D₃ : ℕ}
variable {q₁ : Finset S.label → s.Cell} {d₁ : Finset S.label → ℝ}
variable {V : Motion χ}
open Plot.Model
local notation "D₀[" i "]" => Model.diam (S:=S) i

/-- Start with a close pair of positions and a jump in the index.
The large aspect ratio forces a jump in the diameter, in the same direction. -/
theorem crossing (mi : i ∈ S.M) (mj : j ∈ S.M) (a : f.R.long e i = f.R.long e j)
    (b : Ticks.index (f.q i) < Ticks.index (f.q j))
    (near : dist (f.pos i) (f.pos j) ≤ 4*(s.coarse i).radius) :
    D₀[i] + 500*f.q i < D₀[j] ∧ s.W i < s.W j := by
  let z := max (s.coarse i).radius (S.d j)
  have v := measure (d:=z) mi mj a ((s.scale mi).le.trans (le_max_left ..))
    (near.trans (mul_le_mul_of_nonneg_left (le_max_left ..) (by norm_num))) (le_max_right ..)
  have h : Ticks.tick z ≤ max (s.W i) D₀[j] := by
    rcases max_choice (s.coarse i).radius (S.d j) with l|l
    · unfold z
      rw [l,s.basic mi,Ticks.exact_level]
      exact le_max_left ..
    unfold z
    rw [l]
    exact le_max_right ..
  have r : 10^25*f.q i < f.q j := s.chart.distant mi mj b
  norm_num at r
  have x : 16777216*(s.W i-D₀[i]) < f.q i := (f.w mi s.offset).2
  have y : D₀[j] < s.W j := lt_of_le_of_lt (f.front mj).1 (s.order mj).2.2.2.1
  have g := f.enough mi
  omega

theorem jump (mi : i ∈ S.M) (mj : j ∈ S.M) (a : f.R.long e i = f.R.long e j)
    (b : s.W i < s.W j) (c : s.coarse i ≤ s.leaf j) :
    D₀[i] + 500*f.q i < D₀[j] := by
  have l := s.within mi mj (s.contains i (s.W i)) c
  change dist (f.pos i) (f.pos j) ≤ 4*(s.coarse i).radius at l
  rcases lt_trichotomy (Ticks.index (f.q i)) (Ticks.index (f.q j)) with u|u|u
  · exact (crossing mi mj a u l).1
  · have z : D₀[i] + 1000*f.q i < D₀[j] := s.chart.gap mi mj u b
    have := f.enough mi
    omega
  have v : (s.coarse i).radius ≤ (s.coarse j).radius := by
    rw [s.basic mi,s.basic mj]
    exact Ticks.grow b.le
  have q : dist (f.pos j) (f.pos i) ≤ 4*(s.coarse j).radius := by
    rw [dist_comm]
    exact l.trans (mul_le_mul_of_nonneg_left v (by norm_num))
  exact ((crossing mj mi a.symm u q).2.not_ge b.le).elim

theorem higher (mi : i ∈ S.M) (mj : j ∈ S.M) (l : s.coarse j < s.coarse i) :
    s.W i < s.W j := by
  have v : (s.coarse i).radius < (s.coarse j).radius := s.net.f.strict (Node.ht l)
  rwa [s.basic mi,s.basic mj,Ticks.lt] at v

theorem descend (mi : i ∈ S.M) (mj : j ∈ S.M) (a : f.R.long e i = f.R.long e j)
    (l : s.coarse i < s.coarse j) (c : s.coarse j ≤ s.leaf i) :
    D₀[j] + 500*f.q j < D₀[i] :=
  jump mj mi a.symm (higher mj mi l) c

end
end Voronoi.Ramp
