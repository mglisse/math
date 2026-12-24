import Voronoi.Climb.Initial
import Voronoi.Horizon.Order

/-!
# A repeated long pair controls the change of transverse width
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

theorem shift (f : Model S p) (mi : i ∈ S.M) (mj : j ∈ S.M)
    (u : x ∈ i) (v : x ∈ j) :
    dist (S.Q i x) (S.Q j x) ≤ S.d i + dist (f.pos i) (f.pos j) + S.d j := by
  linarith only [Scene.any f mi u,Scene.any f mj v,
    dist_triangle (S.Q i x) (f.pos i) (S.Q j x),
    dist_triangle_right (f.pos i) (S.Q j x) (f.pos j)]

theorem residual (f : Model S p) (mi : i ∈ S.M) (u : x ∈ i) (v : S.Hit j x y)
    (b : S.d i ≤ d) (c : dist (f.pos i) (f.pos j) ≤ 4*d) (l : S.d j ≤ d) :
    ‖(S.L y).residual (S.Q i x)‖ ≤ 37*f.a j*d := by
  have n := shift f mi v.mem u v.left
  rw [dist_eq_norm] at n
  have r : ‖S.Q i x-S.Q j x‖ ≤ 6*d := by linarith only [n,b,c,l]
  have z := Returns.station_projection f.measured v i
  have t := (f.pa v.mem).le
  linarith only [z,mul_le_mul_of_nonneg_left r t,mul_le_mul_of_nonneg_left l t]

theorem width (mi : i ∈ S.M) (mj : j ∈ S.M) (a : f.R.long e i = f.R.long e j)
    (b : S.d i ≤ d) (c : dist (f.pos i) (f.pos j) ≤ 4*d) (l : S.d j ≤ d) :
    f.Q j*S.d i ≤ 666*(f.Q i*d) := by
  have k := f.roles.long mi e
  have v := f.roles.long mj e
  obtain ⟨x,y⟩ := Prod.mk.inj a
  change f.R.atEnd e i = f.R.atEnd e j at x
  change f.R.z i = f.R.z j at y
  rw [←x,←y] at v
  have t : Powers.width S i (f.R.atEnd e i) (f.R.z i) ≤ 37*f.a j*d :=
    max_le (residual f mi k.right v.symm b c l) (residual f mi k.left v b c l)
  have z := (Climb.long f mi e).thick.trans
    (mul_le_mul_of_nonneg_left t (by norm_num))
  calc
    _ = (f.Q j * f.Q i)*(f.a i*S.d i) := by rw [mul_assoc,←mul_assoc (f.Q i),f.qa mi,one_mul]
    _ ≤ (f.Q j * f.Q i)*(18*(37*f.a j*d)) := mul_le_mul_of_nonneg_left z
      (mul_pos (f.pq mj) (f.pq mi)).le
    _ = 666*(f.Q i*d) := by
      linear_combination 666*f.Q i*d * f.qa mj

theorem measure (mi : i ∈ S.M) (mj : j ∈ S.M) (a : f.R.long e i = f.R.long e j)
    (b : S.d i ≤ d) (c : dist (f.pos i) (f.pos j) ≤ 4*d) (l : S.d j ≤ d) :
    f.q j + Model.diam (S:=S) i ≤ f.q i + Ticks.tick d + 4 := by
  have z := width mi mj a b c l
  have p := f.pq mi
  have r := S.positive_d _ mi
  have m := Ticks.mono (mul_pos (f.pq mj) r) z
  have w := Ticks.mul (f.pq mj) r
  have u := Ticks.mul (by norm_num : (0:ℝ) < 666) (mul_pos p (r.trans_le b))
  have g := Ticks.mul p (r.trans_le b)
  have v := Ticks.low (by norm_num [Ticks.pow16] : (666:ℝ) < Ticks.pow16 3) (by norm_num)
  unfold Model.diam Model.q
  omega

end
end Voronoi.Ramp
