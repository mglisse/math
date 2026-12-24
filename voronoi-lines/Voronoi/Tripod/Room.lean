import Voronoi.Kite.Weighted
import Voronoi.Pupil.Escape

/-!
# Room for a fixed geometric tolerance on every long row
-/

namespace Voronoi.Tripod

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {depth₀ : ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y z : S.label}
variable {N O Z X Y U : R3} {d θ τ ε δ σ A B C D T K R ρ κ η J L : ℝ}
variable {n l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ}
variable {I : Finset (Finset S.label)}
open Breadth Paths ShortPairs
variable {e e' : Bool} {B₁ B₂ : Site R3} {D₀ : R3} {α β γ : ℝ}
open Tickets
variable {R₀ : Trio (Finset S.label) S.label}
open SpatialTree Voronoi.Plot
variable {p : Plot.Parameters χ} {o : ℤ}
variable {f : Model S p} {g : Canopy.Net R3}
variable {s : Scene f} {j₀ j₁ : ℤ}
open Dial Batch Pointer Scalar
variable {b c : Frame R3} {zone : Zone} {h L₀ K₀ : ℕ}
variable {β₁ : Type} {q : Finset S.label → β₁} {a₁ : Tape.Plan s I β₁} {x₀ y₀ z₀ : I}
variable {α₁ ε₁ ε₂ γ₁ γ₂ ξ₁ t₁ t₂ : ℝ} {hard : Prop}

variable {ι : Type} {M : ℕ} {E₀ : Finset (ι × ι)} {L₁ : ι → S.label} {name : ι × ι → β₁}
variable {ref : ι → I} {r₀ : Fin h → ι × ι → I} {V₀ : Finset (ι × ι)} {u v : Fin h}
variable {a₀ c₀ : ι × ι} {o₀ : Suffix.Role}
variable {w : Fin h} {l₁ l₂ : Fin h → ℝ}
open Rail Timeline
variable {A₀ : ℤ} {Q₁ : Finset S.label → R3} {r : Finset S.label → β₁}
variable {a : Bool → Finset S.label → Iris.Tag g}
open Departure

def factor := (10:ℝ)^110 / accuracy

theorem af : accuracy*factor = 10^110 := mul_div_cancel₀ _ accurate.ne'

theorem unit : accuracy ≤ 1 := tiny.trans (by norm_num [Departure.tol])

theorem large : 10^110 ≤ factor :=
  (le_div_iff₀ accurate).mpr (mul_le_of_le_one_right (by norm_num) unit)

structure Tools (p : Plot.Parameters χ) : Prop where
  narrow : p.c ≤ accuracy
  space : Rings.Cap p factor

theorem width_le (f : Model S p) (mi : i ∈ S.M) (z : Zone) :
    Pointer.width f .middle i ≤ Pointer.width f z i := by
  apply div_le_div_of_nonneg_right _ (S.positive_r _ mi).le
  cases z with
  | low => exact Bend.sooner f mi (by decide : (540:ℤ) ≤ 955)
  | middle => exact le_rfl
  | stable => exact (Bend.sooner f mi (by decide : (540:ℤ) ≤ 1000)).trans (Bend.pressure f mi)

theorem room (s : Scene f) (g : Rings.Cap p K) (mi : i ∈ S.M) (mj : j ∈ S.M)
    (log : 1000*(Ticks.tick (S.r i)-Ticks.tick (S.r j)) ≤ 22 * f.q i) (z : Zone) :
    K*Rim.size s i ≤ S.r j*Pointer.width f z i := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (width_le f mi z) (S.positive_r _ mj).le)
  have a := Ticks.mul (S.positive_r _ mj) (width_pos f mi .middle)
  have b := Rings.level_error f true mi
  change _ ≤ Ticks.tick (Pointer.width f .middle i) ∧ Ticks.tick (Pointer.width f .middle i) ≤ _ at b
  refine le_trans (mul_le_mul_of_nonneg_right g.small (Rim.positive s i).le) ?_
  rw [Rim.size,s.basic mi,←Ticks.add]
  apply Ticks.above (mul_pos (S.positive_r _ mj) (width_pos f mi _))
  have := f.w mi s.offset
  have := f.enough mi
  have := f.high mi
  unfold Scene.W
  norm_num [Bend.level,Rings.exponent] at b
  omega

theorem single (s : Scene f) (g : Rings.Cap p K) (mi : i ∈ S.M) (z : Zone) :
    K*Rim.size s i ≤ S.r i*Pointer.width f z i :=
  room s g mi mi (by have := f.enough mi; omega) z

theorem cross (g : Rings.Cap p K) (a : Beam.Pair f e i j)
    (d : s.coarse i = s.coarse j) (z : Zone) :
    K*Rim.size s i ≤ S.r i*Pointer.width f z j := by
  rw [Rim.size,d]
  exact room s g a.later a.mem (Encounter.logs a.symm d.symm) z

end
end Voronoi.Tripod
