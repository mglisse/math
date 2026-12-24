import Voronoi.Mast.Base

/-!
# The maximum diameter in a short pair and radius band
-/

namespace Voronoi.Mast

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
open Bend (Small reach)

structure Band (f : Model S p) (i j : Finset S.label) : Prop where
  mem : i ∈ S.M
  later : j ∈ S.M
  first : Small f i
  second : Small f j
  pair : f.R.short i = f.R.short j
  radius : Guard.band S i = Guard.band S j

namespace Band
variable (b : Band f i j)
include b

theorem symm : Band f j i :=
  ⟨b.later,b.mem,b.second,b.first,b.pair.symm,b.radius.symm⟩

theorem movement (s : Scene f) :
    10^35*dist (f.pos i) (f.pos j) ≤ S.d i+S.d j := by
  have v := s.close _ b.mem (low b.mem b.first)
  rw [b.pair] at v
  linarith only [v,s.close _ b.later (low b.later b.second),
    dist_triangle_left (f.pos i) (f.pos j) (s.ref (f.R.short j)),
    S.positive_d _ b.mem,S.positive_d _ b.later]

theorem angle_le : S.r j*delta f false i j ≤ 32*f.H i+16*f.H j := by
  apply le_of_mul_le_mul_left _ (S.positive_r _ b.mem)
  linarith only [angle b.mem b.later b.pair,
    mul_le_mul_of_nonneg_right (Dial.same b.later b.mem b.radius.symm) (f.ratio b.mem).le]

theorem near (s : Scene f) (h : S.d i ≤ S.d j) :
    2*dist (f.pos i) (f.pos j) ≤ S.d j := by
  linarith only [b.movement s,h,S.positive_d _ b.later]

theorem ray (h : f.t i ≤ f.t j) : 100*S.r j*delta f false i j ≤ f.t j := by
  linarith only [b.angle_le,scale b.mem b.first,scale b.later b.second,h,f.pt b.later]

theorem gap (s : Scene f) (u : Shelter.Clean f) : 1000*(D₀[j]-D₀[i]) < 1005*f.q i := by
  by_contra! h
  have t : Ticks.tick (f.t i) ≤ D₀[i]+f.q i+1 := (f.raised b.mem).2
  have := f.enough b.mem
  have a : Ticks.tick (f.t i) < D₀[j] := by omega
  have d := (Ticks.less (S.positive_d _ b.later) a).le
  exact u i b.mem j b.later ⟨b.pair,b.radius,h,
    b.near s ((Shelter.late f b.mem).trans d),b.ray (d.trans (Shelter.late f b.later))⟩

theorem witness (s : Scene f) (u : Shelter.Clean f)
    (idx : Ticks.index (f.q i) < Ticks.index (f.q j))
    (near : ∀ e, dist (point f e i) (point f e j) ≤ S.d j)
    (low₀ : 1000*(D₀[i]-D₀[j]) ≤ 990*f.q j) :
    Sentry.Seen s j := by
  have d := s.chart.distant b.mem b.later idx
  norm_num at d
  have y : f.t i ≤ reach f j 991 := by
    apply le_of_lt
    apply Ticks.below
    have := f.enough b.later
    have := f.raised b.mem
    unfold Bend.level Model.diam
    unfold Model.diam at low₀
    omega
  apply Bend.witness s b.mem b.later b.pair b.radius idx (b.gap s u) near y
  have a : f.H j ≤ reach f j 991 := b.second.trans (Bend.sooner f b.later (by decide))
  linarith only [a,b.angle_le,low b.mem b.first,y,Bend.pos f j 991]

end Band

end
end Voronoi.Mast
