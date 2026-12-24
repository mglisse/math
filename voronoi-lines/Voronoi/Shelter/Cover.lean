import Voronoi.Dial.Bands
import Voronoi.Depot.Remove

/-!
# A larger mark on the same pair and band
-/

namespace Voronoi.Shelter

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

structure Cover (f : Model S p) (i j : Finset S.label) : Prop where
  pair : f.R.short i = f.R.short j
  band : Guard.band S i = Guard.band S j
  gap : 1005*f.q i ≤ 1000*(D₀[j]-D₀[i])
  near : 2*dist (f.pos i) (f.pos j) ≤ S.d j
  small : 100*S.r j*delta f false i j ≤ f.t j

theorem late (f : Model S p) (m : i ∈ S.M) : S.d i ≤ f.t i := by
  rw [←f.time m]
  exact le_mul_of_one_le_left (S.positive_d _ m).le ((one_le_pow₀ (by norm_num) : (1:ℝ) ≤ 10^300).trans (f.power m))

def deltaAt (f : Model S p) (e : Bool) (i : Finset S.label) :=
  ‖pole f e i-pole f false i‖

theorem endpoint (f : Model S p) (m : i ∈ S.M) (e : Bool) :
    S.r i*deltaAt f e i ≤ f.len i := by
  unfold deltaAt pole
  rw [same_station m,← dist_eq_norm,dist_comm]
  exact difference f e i

namespace Cover
variable (h : Cover f i j)
include h

theorem grows (mi : i ∈ S.M) : D₀[i] + f.q i + 100 ≤ D₀[j] := by
  have := h.gap
  have := f.enough mi
  omega

theorem order (mi : i ∈ S.M) (mj : j ∈ S.M) : S.d i < S.d j := by
  by_contra! a
  have z : D₀[j] ≤ D₀[i] := Ticks.mono (S.positive_d _ mj) a
  have := h.grows mi
  have := f.enough mi
  omega

end Cover

/-- Only the order of the diameters is needed for the angular test.
The comparison also applies to the maximum in a single band. -/
structure Comparison (f : Model S p) (i j : Finset S.label) : Prop where
  pair : f.R.short i = f.R.short j
  band : Guard.band S i = Guard.band S j
  order : S.d i ≤ S.d j
  near : 2*dist (f.pos i) (f.pos j) ≤ S.d j
  small : 100*S.r j*delta f false i j ≤ f.t j

theorem Cover.compare (h : Cover f i j) (mi : i ∈ S.M) (mj : j ∈ S.M) :
    Comparison f i j := ⟨h.pair,h.band,(h.order mi mj).le,h.near,h.small⟩

namespace Comparison
variable (h : Comparison f i j)
include h

theorem both (mi : i ∈ S.M) (mj : j ∈ S.M) (e : Bool) :
    50*S.r j*delta f e i j ≤ f.t j := by
  have a : delta f e i j ≤ deltaAt f e i+delta f false i j+deltaAt f e j := by
    unfold delta deltaAt
    linarith only [norm_sub_le_norm_sub_add_norm_sub (pole f e i) (pole f false i) (pole f e j),
      norm_sub_le_norm_sub_add_norm_sub (pole f false i) (pole f false j) (pole f e j),
      norm_sub_rev (pole f false j) (pole f e j)]
  have b := mul_le_mul_of_nonneg_right (same mj mi h.band.symm)
    (show 0 ≤ deltaAt f e i from norm_nonneg _)
  linarith only [b,endpoint f mi e,endpoint f mj e,h.small,Dial.short f mi,Dial.short f mj,
    late f mj,h.order,S.positive_d _ mj,
    mul_le_mul_of_nonneg_left a (S.positive_r _ mj).le]

theorem near_end (mi : i ∈ S.M) (mj : j ∈ S.M) (e : Bool) :
    10*dist (point f e i) (point f e j) ≤ 6*S.d j := by
  linarith only [movement f e i j,h.near,h.order,Dial.short f mi,Dial.short f mj,S.positive_d _ mj]

end Comparison

end
end Voronoi.Shelter
