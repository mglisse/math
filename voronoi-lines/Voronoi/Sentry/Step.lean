import Voronoi.Sentry.Repeat

/-!
# A start reaching the fine cell forces an increase of aspect
-/

namespace Voronoi.Sentry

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
open Beam

structure Step (s : Scene f) (i j : Finset S.label) : Prop
    extends Compass.Next (s:=s) s.coarse (fun a b => s.coarse a ≤ s.fine b) i j where
  mem : i ∈ S.M
  later : j ∈ S.M

namespace Step
variable (b : Step s i j)
include b

theorem reach : Model.lower (S:=S) j ≤ s.W i := by
  have v : (s.fine j).radius ≤ (s.coarse i).radius := s.net.f.grow (Node.higher b.add)
  rwa [s.lo b.later,s.basic b.mem,Ticks.le] at v

theorem index : Ticks.index (f.q i) < Ticks.index (f.q j) := by
  by_contra! p
  have t : s.W i < D₀[j] - 32 := s.chart.skip b.mem b.later p (Ramp.higher b.mem b.later b.high)
  have := b.reach
  have := Model.middle b.later
  omega

theorem distant : 10000000000000000000000000*f.q i < f.q j := by
  have v := s.chart.distant b.mem b.later b.index
  norm_num at v
  exact v

theorem spread : f.q i < 17592186044416*(s.W j-s.W i) :=
  s.chart.spread b.mem b.index.le (Ramp.higher b.mem b.later b.high)

theorem upper : 16*(s.coarse i).radius ≤ (s.coarse j).radius := by
  rw [s.basic b.mem,s.basic b.later,←Ticks.succ,Ticks.le]
  exact Ramp.higher b.mem b.later b.high

theorem near (e : Bool) : dist (point f e i) (point f e j) ≤ 20*(s.coarse j).radius := by
  rw [dist_comm]
  linarith only [b.upper,Dial.coarse s b.mem b.later b.low e,(s.coarse i).pos]

theorem height : s.W j - key f j/1000 ≤ Ticks.tick (f.height i) := by
  have := b.reach
  have := b.distant
  have := approx f b.later
  have := f.enough b.later
  have := f.enough b.mem
  have := f.lowered b.mem
  have v := f.w b.mem s.offset
  have u := f.w b.later s.offset
  have y := Model.middle b.later
  unfold Scene.W at *
  unfold Model.diam at *
  omega

theorem time : Ticks.tick (f.t i) < cap s j := by
  have := b.distant
  have := approx f b.later
  have := f.enough b.later
  have := Ramp.higher b.mem b.later b.high
  have := f.raised b.mem
  have v := s.order b.mem
  unfold cap
  unfold Model.diam at v
  omega

end Step

end
end Voronoi.Sentry
