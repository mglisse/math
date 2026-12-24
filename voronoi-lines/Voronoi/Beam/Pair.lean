import Voronoi.Beam.Move

/-!
# The midpoint comparison on the chosen long pairs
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

structure Pair (f : Model S p) (e : Bool) (i j : Finset S.label) : Prop where
  mem : i ∈ S.M
  later : j ∈ S.M
  pair : f.R.long e i = f.R.long e j
  calm : 10^10*S.r i*S.r j*delta f e i j ≤ S.r j*f.t i + S.r i*f.t j

namespace Pair
variable (b : Pair f e i j)
include b

theorem symm : Pair f e j i := by
  refine ⟨b.later,b.mem,b.pair.symm,?_⟩
  rw [Dial.flip,mul_right_comm (10^10:ℝ),add_comm]
  exact b.calm

theorem left : f.R.atEnd e i = f.R.atEnd e j := congrArg Prod.fst b.pair
theorem right : f.R.z i = f.R.z j := congrArg Prod.snd b.pair

theorem first : Long f i (f.R.atEnd e i) (f.R.z i) := Climb.long f b.mem _
theorem next : Long f j (f.R.atEnd e i) (f.R.z i) := by
  rw [b.left,b.right]
  exact Climb.long f b.later _

theorem angle_le : Calm f i j (f.R.atEnd e i) := by
  have v := b.calm
  unfold delta pole at v
  rw [←b.left] at v
  exact v

theorem same (h : Guard.band S i = Guard.band S j) : S.d i ≤ 20*S.d j :=
  same_band b.first b.next b.angle_le h

theorem gap (h : Guard.band S i < Guard.band S j) : 10^14*S.d i ≤ S.d j :=
  separated b.first b.next b.angle_le h

theorem contacts (h : z = f.R.atEnd e i ∨ z = f.R.z i) :
    dist (S.Q j z) (S.Q i z) ≤ S.d i+S.d j ∧
    S.d j ≤ 3*S.d i+5*dist (S.Q j z) (S.Q i z) :=
  move b.first b.next b.angle_le h

theorem station : dist (point f e j) (point f e i) ≤ S.d i+S.d j ∧
    S.d j ≤ 3*S.d i+5*dist (point f e j) (point f e i) := by
  unfold Dial.point
  rw [←b.left]
  exact b.contacts (.inl rfl)

theorem shift : dist (f.pos i) (f.pos j) ≤ 2*(S.d i+S.d j) ∧
    S.d j ≤ 4*S.d i+6*dist (f.pos i) (f.pos j) := by
  have w := movement f e j i
  rw [dist_comm (f.pos j)] at w
  have l := dist_triangle (f.pos i) (point f e i) (f.pos j)
  rw [dist_comm (f.pos i) (point f e i)] at l
  have y := dist_triangle_left (point f e i) (f.pos j) (point f e j)
  constructor <;> linarith only [b.station.1,b.station.2,w,l,y,
    difference f e i,difference f e j,Dial.short f b.mem,Dial.short f b.later,
    S.positive_d _ b.mem,S.positive_d _ b.later,dist_nonneg (x:=f.pos i) (y:=f.pos j)]

theorem width : f.q j + D₀[i] ≤ f.q i + max D₀[i] D₀[j] + 4 := by
  let d := max (S.d i) (S.d j)
  have l : S.d i ≤ d := le_max_left ..
  have r : S.d j ≤ d := le_max_right ..
  have g := Ramp.measure b.mem b.later b.pair l
    (by linarith only [l,r,b.shift.1] : dist (f.pos i) (f.pos j) ≤ 4*d) r
  have z : Ticks.tick d ≤ max D₀[i] D₀[j] := by
    rcases max_choice (S.d i) (S.d j) with h|h
    · unfold d
      rw [h]
      exact le_max_left ..
    unfold d
    rw [h]
    exact le_max_right ..
  omega

end Pair

end
end Voronoi.Beam
