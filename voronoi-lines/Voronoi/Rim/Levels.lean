import Voronoi.Rim.Lower

/-!
# A repeated physical pair cannot have a larger level and a small diameter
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

theorem price (s : Scene f) (mi : i ∈ S.M) (mj : j ∈ S.M)
    (a : f.R.long e i = f.R.long e j) (b : size s j ≤ size s i)
    (l : dist (f.pos i) (f.pos j) ≤ 100 * size s i) :
    f.q i + D₀[j] ≤ f.q j + s.W i + 6 := by
  let d := Ticks.pow16 2 * size s i
  have v : (256:ℝ) * size s i = d := by norm_num [d,Ticks.pow16]
  have z : size s i ≤ d := by linarith only [v,positive s i]
  have t := Ramp.measure (d:=d) mj mi a.symm ((s.scale mj).le.trans (b.trans z))
    (by rw [dist_comm]; linarith only [v,l,positive s i]) ((s.scale mi).le.trans z)
  have w : Ticks.tick d = 2+s.W i := by
    unfold d
    rw [Ticks.shift 2 (positive s i),size,s.basic mi,Ticks.exact_level]
  omega

theorem levels (mi : i ∈ S.M) (mj : j ∈ S.M)
    (a : f.R.long e i = f.R.long e j) (g : size s j < size s i)
    (l : dist (f.pos i) (f.pos j) ≤ 100 * size s i) : s.W j+32 < D₀[i] := by
  have v : s.W j < s.W i := by
    rwa [size,size,s.basic mi,s.basic mj,Ticks.lt] at g
  rcases le_or_gt (Ticks.index (f.q i)) (Ticks.index (f.q j)) with u|u
  · have t : s.W j < D₀[i]-32 := s.chart.skip mj mi u v
    omega
  have h : 10^25*f.q j < f.q i := s.chart.distant mj mi u
  norm_num at h
  have m := price s mi mj a g.le l
  have ci : 16777216*(s.W i-D₀[i]) < f.q i := (f.w mi s.offset).2
  have cj : 16777216*(s.W j-D₀[j]) < f.q j := (f.w mj s.offset).2
  have t := f.enough mj
  omega

end
end Voronoi.Rim
