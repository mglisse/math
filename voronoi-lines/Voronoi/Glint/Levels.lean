import Voronoi.Glint.Near

/-!
# The width test at two nested coarse cells
-/

namespace Voronoi.Glint

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {depth₀ : ℕ}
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
open Batch Propagation
variable {b : Frame R3} {zone : Zone} {α₁ ε₁ ε₂ γ₁ γ₂ ξ₁ t₁ t₂ : ℝ}
variable {h N L₀ K₀ B k : ℕ} {u v : ℕ → ℕ}
variable {r₁' : Finset S.label → s.Cell} {J₁ : Finset (Finset S.label)}
variable {name : Finset S.label → ℕ}
open Pointer Beacon

theorem step (mi : i ∈ S.M) (mj : j ∈ S.M)
    (a : f.R.long e i = f.R.long e j) (l : s.coarse i < s.coarse j) :
    s.W j+100 < D₀[i] := by
  have v := Ramp.higher mj mi l
  have t := s.within mi mj (s.contains i (s.W i)) (l.le.trans (s.contains j (s.W j)))
  change dist (f.pos i) (f.pos j) ≤ 4*(s.coarse i).radius at t
  have dj : S.d j ≤ (s.coarse i).radius := (s.scale mj).le.trans (s.net.f.grow (Node.higher l.le))
  have p := Ramp.measure mj mi a.symm dj (by rw [dist_comm]; exact t) (s.scale mi).le
  rw [s.basic mi,Ticks.exact_level] at p
  have vi : 16777216*(s.W i-D₀[i]) < f.q i := (f.w mi s.offset).2
  have vj : 16777216*(s.W j-D₀[j]) < f.q j := (f.w mj s.offset).2
  have z := f.enough mj
  rcases lt_trichotomy (Ticks.index (f.q i)) (Ticks.index (f.q j)) with u|u|u
  · exact (v.asymm (Ramp.crossing (s:=s) mi mj a u t).2).elim
  · have g : D₀[j]+1000*f.q j < D₀[i] := s.chart.gap mj mi u.symm v
    omega
  have g : 10^25*f.q j < f.q i := s.chart.distant mj mi u
  norm_num at g
  omega

theorem nested (mi : i ∈ S.M) (mj : j ∈ S.M)
    (a : f.R.long e i = f.R.long e j) (l : s.coarse i < s.coarse j) :
    100 * (s.coarse j).radius ≤ S.d i := by
  rw [s.basic mj]
  have z := step mi mj a l
  refine (Ticks.jump (Ticks.pos (s.W j)) (S.positive_d _ mi)
    (by norm_num [Ticks.pow16] : (100:ℝ) ≤ Ticks.pow16 2) ?_).le
  rw [Ticks.exact_level]
  unfold Model.diam at z
  omega

theorem room (s : Scene f) (mi : i ∈ S.M) :
    100 * S.d i ≤ (s.coarse i).radius := by
  rw [s.basic mi]
  refine (Ticks.jump (S.positive_d _ mi) (Ticks.pos _) (by norm_num [Ticks.pow16] :
    (100:ℝ) ≤ Ticks.pow16 2) ?_).le
  have v : f.q i < 17179869184 * (s.W i-D₀[i]) := (f.w mi s.offset).1
  have z := f.enough mi
  rw [Ticks.exact_level]
  unfold Model.diam at v
  omega

end
end Voronoi.Glint
