import Voronoi.Compass.Visits

/-!
# Leaving a final visit and spacing the retained rows
-/

namespace Voronoi.Compass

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
open Duo
variable {q₀ t₀ r₂ : Finset S.label → s.Cell}
variable {step : Finset S.label → Finset S.label → Prop}
variable {h : ℕ}
variable {c₀ : Settings p}

namespace Visits
variable (v : Visits s c₀ q₀ step I A₀ O T)
include v

theorem loc (r : Fin n) (x : E₀) : Located f O T (A₀ r x) :=
  c₀.locate (v.test.sub (v.mem ..)) v.ranges.pos
    ((v.ranges.low r x).trans (v.test.time _ (v.mem ..))) (v.ranges.near r x)

theorem advance (a : r₀ < r₁) (l : r₁.val+1 < n) (x : E₀) :
    Advance s T (A₀ r₀ x) (A₀ r₁ x) := by
  let k : Fin n := ⟨r₁.val+1,l⟩
  have b := v.follow a x
  have w := v.test.advance (v.mem ..) (v.mem ..) (v.mem ..) b
    (v.follow (show r₁ < k from Nat.lt_succ_self _) x)
    (v.follow (lt_trans a (show r₁ < k from Nat.lt_succ_self _)) x).low
  exact ⟨b.pair,w.turn,fun e => by
    rw [mul_assoc]
    exact c₀.angular v.ranges.pos (v.ranges.low r₀ x) (w.last e)⟩

theorem gap (a : r₀.val+3 ≤ r₁.val) (x y : E₀) :
    Duo.Gap f T (A₀ r₀ x) (A₀ r₁ y) := by
  let i : Fin n := ⟨r₀.val+1,by omega⟩
  let j : Fin n := ⟨r₀.val+2,by omega⟩
  have b : r₀ < i := Nat.lt_succ_self _
  have l : i < j := Nat.lt_succ_self _
  have d : j < r₁ := a
  have u := v.test.cross (v.mem ..) (v.mem ..) (v.mem ..) (v.follow b x) (v.follow l x)
  have w := v.ranges.strict c₀.large d x y
  have m := v.test.sub (v.mem r₀ x)
  have z : 20*T ≤ (q₀ (A₀ r₀ x)).radius := (mul_le_mul_of_nonneg_right
    (by linarith only [c₀.big] : 20 ≤ c₀.R) v.ranges.pos.le).trans (v.ranges.low r₀ x)
  apply le_trans _ (u.trans (w.le.trans (v.test.time _ (v.mem ..))))
  exact mul_le_mul_of_nonneg_left (Dial.mono f m
    ((S.positive_d _ m).le.trans (le_max_left ..)) (max_le_max le_rfl z)) (by norm_num)

theorem graph (k : 3*(2*c₀.rows)+1 ≤ n) :
    Timeline.Cheap E₀ (Orders.density (c₀.fee (levels S.n))) := by
  apply Duo.graph (s:=s) (O:=O) (T:=T) (A₁:=fun i => A₀ (Ramp.pick k i)) _ c₀.test
  refine ⟨fun _ _ => v.loc ..,fun _ _ => v.edge ..,fun _ _ h => v.gap (Ramp.skip k h),?_⟩
  intro i j l a
  exact v.advance (show Ramp.pick k i < Ramp.pick k j from
    Fin.lt_def.mpr (by have := Ramp.skip k l; omega))
    (by unfold Ramp.pick; dsimp; omega) a

end Visits

end
end Voronoi.Compass
