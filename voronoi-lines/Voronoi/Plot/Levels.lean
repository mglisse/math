import Voronoi.Plot.Short

/-!
# All the spatial paths on a single integer axis
-/

namespace Voronoi.Plot

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N O Z X Y U V : R3} {d r s c θ τ ε δ σ A B C D E T K M R ρ κ η J L : ℝ}
variable {n l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ}
variable {a t : Finset S.label → ℝ} {I : Finset (Finset S.label)}
open Breadth Paths ShortPairs
variable {e e' : Bool} {B₁ B₂ : Site R3} {D₀ : R3} {α β γ : ℝ}
open Tickets
variable {R₀ : Trio (Finset S.label) S.label}
variable {p : Parameters χ} {o : ℤ}

namespace Model
variable (f : Model S p)

def root (i : Finset S.label) := f.Q i ^ (((68719476736:ℕ) : ℝ)⁻¹)
def last (i : Finset S.label) := Ticks.tick (f.len i)
def diam (i : Finset S.label) := Ticks.tick (S.d i)
def mid (i : Finset S.label) := S.d i / 10^20
def lower (i : Finset S.label) := Ticks.tick (mid (S:=S) i)
def start (i : Finset S.label) := Ticks.tick (Leaps.upper S f.root i)
def coarse (o : ℤ) (i : Finset S.label) := Ticks.W (diam (S:=S) i) (f.q i) o
def far (o : ℤ) (i : Finset S.label) := Ticks.U (diam (S:=S) i) (f.q i) o
def narrow (i : Finset S.label) := diam (S:=S) i + (101*f.q i)/100
def wide (i : Finset S.label) := diam (S:=S) i + 201*f.q i

theorem proot (m : i ∈ S.M) : 0 < f.root i := Real.rpow_pos_of_pos (f.pq m) _

theorem exact (m : i ∈ S.M) : f.root i^68719476736 = f.Q i := by
  have b := Real.rpow_inv_natCast_pow (f.pq m).le (by decide : (68719476736 : ℕ) ≠ 0)
  exact b

theorem one_root (m : i ∈ S.M) : 1 ≤ f.root i :=
  Real.one_le_rpow (f.one m) (by positivity)

theorem index (m : i ∈ S.M) : Ticks.Index (f.q i) (Ticks.index (f.q i)) :=
  Ticks.index_ok (f.enough m)

theorem front (m : i ∈ S.M) :
    diam (S:=S) i ≤ f.start i ∧ 68719476736*(f.start i-diam (S:=S) i) ≤ f.q i+68719476736 := by
  have z := Ticks.pow (f.proot m) 68719476736
  norm_num only [Nat.cast_ofNat,f.exact m] at z
  have t := Ticks.mul (f.proot m) (S.positive_d _ m)
  have a : 0 ≤ Ticks.tick (f.root i) := Ticks.tick_one.symm.trans_le
    (Ticks.mono one_pos (f.one_root m))
  unfold diam start Leaps.upper q
  omega

theorem middle (m : i ∈ S.M) : diam (S:=S) i-17 ≤ lower (S:=S) i ∧ lower (S:=S) i ≤ diam (S:=S) i-16 := by
  have h : Ticks.tick ((10:ℝ)^20) = 16 := by
    have l : Ticks.pow16 16 ≤ (10:ℝ)^20 := by norm_num [Ticks.pow16]
    have r : (10:ℝ)^20 < Ticks.pow16 17 := by norm_num [Ticks.pow16]
    have := Ticks.high l
    have := Ticks.low r (by norm_num)
    omega
  have a := Ticks.div (S.positive_d _ m) (by norm_num : (0:ℝ) < 10^20)
  rw [h] at a
  unfold diam lower mid
  omega

theorem w (m : i ∈ S.M) (o : ℤ) :
    f.q i < 17179869184*(f.coarse o i-diam (S:=S) i) ∧ 16777216*(f.coarse o i-diam (S:=S) i) < f.q i :=
  Ticks.w_bounds (f.index m) _ _

theorem outer (m : i ∈ S.M) (o : ℤ) :
    97*f.q i < 100*(f.far o i-diam (S:=S) i) ∧ 100*(f.far o i-diam (S:=S) i) < 98*f.q i :=
  Ticks.u_bounds (f.index m) _ _

theorem order (m : i ∈ S.M) (o : ℤ) :
    f.last i < lower (S:=S) i ∧ lower (S:=S) i < diam (S:=S) i ∧ diam (S:=S) i ≤ f.start i ∧ f.start i < f.coarse o i ∧
    f.coarse o i < f.far o i ∧ f.far o i < f.narrow i ∧ f.narrow i < f.wide i := by
  have z : 101*f.q i + f.last i ≤ diam (S:=S) i := f.deep m
  have := middle m
  have := f.front m
  have := f.w m o
  have := f.outer m o
  have := f.enough m
  unfold narrow wide
  omega

end Model

end
end Voronoi.Plot
