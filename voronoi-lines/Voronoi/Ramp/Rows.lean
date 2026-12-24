import Voronoi.Ramp.Stretch

/-!
# Passing the diameter jump from one edge to another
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
variable {f : Model S p} {g : Canopy.Net R3}
variable {s : Scene f} {j₀ j₁ : ℤ}
variable {w w' : s.Cell → ℕ} {h F n₁ n₂ D₁ D₂ : ℕ}
variable {B₀ : Stations.Data S.label} {π : ℕ → ℕ} {M₀ D₃ : ℕ}
variable {q₁ : Finset S.label → s.Cell} {d₁ : Finset S.label → ℝ}
variable {V : Motion χ}
open Plot.Model
local notation "D₀[" i "]" => Model.diam (S:=S) i
variable {E₀ : Finset (S.label × S.label)} {A₀ : Fin n → E₀ → Finset S.label}
variable {r₀ r₁ : Fin n} {a₀ a₁ : ↥E₀}

def position (f : Model S p) (i : Finset S.label) (_ : Bool) := f.pos i

structure Rows (s : Scene f) (e : Bool) (A : Fin n → E₀ → Finset S.label)
    (O : R3) (T R : ℝ) : Prop where
  mem : ∀ i x, A i x ∈ S.M
  edge : ∀ i (x : E₀), f.R.long e (A i x) = x.val
  together : ∀ i j x, s.coarse (A i x) ≤ s.leaf (A j x)
  ranges : Horizon.Ranges s.coarse (position f) A O T R
  large : 10^30 ≤ R

namespace Rows
variable (b : Rows s e A₀ O T R)
include b

theorem jump_along (l : r₀ < r₁) (a : E₀) :
    D₀[A₀ r₀ a] + 500*f.q (A₀ r₀ a) < D₀[A₀ r₁ a] := by
  have v := b.ranges.strict (by linarith only [b.large]) l a a
  rw [s.basic (b.mem ..),s.basic (b.mem ..),Ticks.lt] at v
  exact jump (b.mem ..) (b.mem ..) ((b.edge _ _).trans (b.edge _ _).symm)
    v (b.together ..)

theorem advance (l : r₀ < r₁) (a : E₀) :
    (s.coarse (A₀ r₀ a)).radius < S.d (A₀ r₁ a) ∧
    10^25*f.t (A₀ r₀ a) ≤ S.d (A₀ r₁ a) := by
  have z := b.jump_along l a
  have y := scale_gap f (b.mem ..) (b.mem ..) s.offset z
  have h := Model.middle (b.mem r₁ a)
  have pd := S.positive_d _ (b.mem r₁ a)
  constructor
  · rw [s.basic (b.mem ..)]
    apply lt_of_lt_of_le _ (Ticks.lower pd)
    apply Ticks.strict
    change f.coarse s.offset (A₀ r₀ a) < D₀[A₀ r₁ a]
    omega
  have g : (10:ℝ)^25 ≤ Ticks.pow16 100 := by norm_num [Ticks.pow16]
  exact (Ticks.jump (f.pt (b.mem ..)) pd g (by rw [add_comm]; exact y.2.2)).le

theorem across (l : r₀.val+3 ≤ r₁.val) (x y : E₀) :
    R*S.d (A₀ r₀ x) ≤ S.d (A₀ r₁ y) ∧ 10^25*f.t (A₀ r₀ x) ≤ S.d (A₀ r₁ y) := by
  let i : Fin n := ⟨r₀.val+1,by omega⟩
  let j : Fin n := ⟨r₀.val+2,by omega⟩
  have a : r₀ < i := Nat.lt_succ_self _
  have c : i < j := Nat.lt_succ_self _
  have d : j < r₁ := l
  have h := (b.advance d y).1.le
  have v : 1 ≤ R := by linarith only [b.large]
  refine ⟨(mul_le_mul_of_nonneg_left (s.scale (b.mem r₀ x)).le
    (zero_le_one.trans v)).trans ((b.ranges.grow _ _ (a.trans c) x y).trans h),?_⟩
  have z := (b.advance a x).2.trans (s.scale (b.mem ..)).le
  exact z.trans ((le_mul_of_one_le_left (s.coarse _).pos.le v).trans
    ((b.ranges.grow _ _ c x y).trans h))

theorem close (t : Fin n) (l : 0 < t.val) (x : E₀) :
    100 * dist (S.Q (A₀ t x) x.val.1) O ≤ S.d (A₀ t x) := by
  let i : Fin n := ⟨0,by omega⟩
  have z := (b.ranges.low i x).trans (b.advance (r₀:=i) (r₁:=t) l x).1.le
  have u := b.ranges.near t x false
  change dist (f.pos (A₀ t x)) O ≤ T at u
  have g := mul_le_mul_of_nonneg_right b.large b.ranges.pos.le
  have m := b.mem t x
  have r := f.tiny m
  have d : 1000*f.len (A₀ t x) ≤ S.d (A₀ t x) := by
    have q := (f.over_height m).trans (Climb.below m)
    have h : (1000:ℝ) ≤ 10^220 := (show (1000:ℝ) ≤ 10^3 by norm_num).trans
      (pow_le_pow_right₀ (by norm_num) (by decide))
    exact (mul_le_mul_of_nonneg_right h (f.pl m).le).trans (r.le.trans q)
  have eq : f.R.atEnd e (A₀ t x) = x.val.1 := congrArg Prod.fst (b.edge t x)
  rw [←eq]
  linarith only [Scene.end_dist f (A₀ t x) e,d,z,g,u,b.ranges.pos,
    dist_triangle (S.Q (A₀ t x) (f.R.atEnd e (A₀ t x))) (f.pos (A₀ t x)) O]

end Rows

end
end Voronoi.Ramp
