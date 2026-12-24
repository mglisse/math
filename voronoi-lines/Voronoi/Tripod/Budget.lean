import Voronoi.Tripod.Frame

/-!
# Allowing for a prescribed angular and spatial accuracy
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

theorem scale (s : Scene f) (mi : i ∈ S.M)
    (budget : factor * Rim.size s i ≤ S.r i*θ) (z : θ ≤ 10^30*α) :
    10^7*Rim.size s i ≤ accuracy*(S.r i*α) := by
  have t := mul_le_mul_of_nonneg_left (budget.trans (mul_le_mul_of_nonneg_left z
    (S.positive_r _ mi).le)) accurate.le
  rw [←mul_assoc,af] at t
  linarith only [t,Rim.positive s i]

theorem own (s : Scene f) (g : Tools p) (mi : i ∈ S.M) (zone : Zone)
    (z : Pointer.width f zone i ≤ 10^30*α) :
    10^7*Rim.size s i ≤ accuracy*(S.r i*α) :=
  scale s mi (single s g.space mi zone) z

theorem stable {s : Scene f} (mi : i ∈ S.M)
    (d : 10^7*Rim.size s i ≤ accuracy*(S.r i*α))
    (a : α ≤ 10^60*theta f i) : Rail.Stable f i α := by
  have t := pos_of_mul_pos_right (lt_of_lt_of_le
    (mul_pos (by norm_num) (Rim.positive s i)) d) accurate.le
  have w := d.trans (mul_le_of_le_one_left t.le unit)
  refine ⟨?_,a⟩
  rw [Pointer.angle,←mul_div_assoc,div_le_iff₀ (S.positive_r _ mi)]
  have l : S.d i ≤ Rim.size s i := (s.scale mi).le
  linarith only [w,l,f.pl mi,compressed f mi,Rim.positive s i]

theorem far (s : Scene f) (g : Tools p) (mi : i ∈ S.M) (z : Zone)
    (d : Pointer.width f z i ≤ 10^50 * α) : Voyage.Large s α i := by
  have t := (mul_le_mul_of_nonneg_right large (Rim.positive s i).le).trans
    ((single s g.space mi z).trans (mul_le_mul_of_nonneg_left d (S.positive_r _ mi).le))
  change 10^22*Rim.size s i ≤ _
  linarith only [t,Rim.positive s i]

open Iris
structure Space (m : ℕ) : Prop where
  frame : factor ≤ Iris.ratio m
  gaps : Vane.rate ≤ Iris.ratio m

theorem enough (d : ℕ) : ∃ m ≥ d, Space m := by
  let F := max factor Vane.rate
  let m := max d (Ticks.tick F + 1).toNat
  have b : F ≤ Iris.ratio m := (Ticks.upper _).le.trans
    (Ticks.grow (by unfold m; omega))
  exact ⟨m,le_max_left ..,(le_max_left ..).trans b,(le_max_right ..).trans b⟩

theorem prepare (P : Angles χ) (E : ℝ) (d : ℤ) :
    ∃ p : Plot.Parameters χ, p.angles = P ∧ E ≤ p.J ∧
      E * p.c ≤ 1 ∧ d ≤ p.depth ∧ Tools p := by
  let F := max E factor
  let D := max d (1000*(Ticks.tick factor+1))
  obtain ⟨p,h,r,t,q⟩ := Gate.prepare P F D
  have l := mul_le_mul_of_nonneg_right (show factor ≤ F from le_max_right ..) p.units.pos.le
  have v := mul_le_mul_of_nonneg_left (l.trans t) accurate.le
  rw [←mul_assoc,af,mul_one] at v
  refine ⟨p,h,(le_max_left ..).trans r,
    (mul_le_mul_of_nonneg_right (le_max_left ..) p.units.pos.le).trans t,
    (le_max_left ..).trans q,?_,?_,?_⟩
  · linarith only [v,p.units.pos]
  · linarith only [Tripod.large]
  exact (Ticks.upper _).le.trans (Ticks.grow (by unfold D at q; omega))

end
end Voronoi.Tripod
