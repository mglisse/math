import Voronoi.Mast.Order

/-!
# How much of the aspect remains above the larger cell
-/

namespace Voronoi.Gain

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
open Mast
open Compass (Settings)
variable {c₀ : Settings p}
variable {name : Finset S.label → ℕ} {I₁ : Finset (Finset S.label)}
variable {F₀ : ℕ}
variable {τ₀ : Finset S.label → ℕ}

theorem left (s : Scene f) (mi : i ∈ S.M) :
    f.q i ≤ 50*(Ticks.tick (f.t i)-s.U i) := by
  have y := f.outer mi s.offset
  have z : D₀[i]+f.q i ≤ Ticks.tick (f.t i) := (f.raised mi).1
  unfold Scene.U
  omega

theorem right (s : Scene f) (mi : i ∈ S.M) :
    s.U i ≤ D₀[i]+f.q i := by
  have y := f.outer mi s.offset
  have := f.enough mi
  unfold Scene.U
  omega

theorem step (s : Scene f) (mi : i ∈ S.M) (mj : j ∈ S.M) (h : T ≤ scaleAt s i)
    (l : S.d j ≤ T) (g : f.t i ≤ scaleAt s j) : f.q i ≤ 50*f.q j := by
  have a : D₀[j] ≤ s.U i := by
    have v := Ticks.mono (S.positive_d _ mj) (l.trans h)
    unfold scaleAt at v
    rwa [s.outer mi,Ticks.exact_level] at v
  have b : Ticks.tick (f.t i) ≤ s.U j := by
    have v := Ticks.mono (f.pt mi) g
    unfold scaleAt at v
    rwa [s.outer mj,Ticks.exact_level] at v
  have := left s mi
  have := right s mj
  omega

theorem cost (s : Scene f) (mi : i ∈ S.M) (h : T ≤ scaleAt s i) :
    Ticks.tick (Dial.cost f i (Duo.span S T i)) ≤ Ticks.tick (f.t i)+3*f.q i := by
  have w : Duo.span S T i ≤ Ticks.pow16 (s.U i+2) := by
    have v := s.travel mi
    unfold Duo.span
    unfold scaleAt at h
    rw [Ticks.add,←s.outer mi]
    have z : (20:ℝ) ≤ Ticks.pow16 2 := by norm_num [Ticks.pow16]
    apply max_le
    · exact v.1.trans (le_mul_of_one_le_right (s.far i).pos.le (by linarith only [z]))
    rw [mul_comm (20:ℝ)]
    exact mul_le_mul h z (by norm_num) (s.far i).pos.le
  have p := (S.positive_d _ mi).trans_le (le_max_left (S.d i) (20*T))
  have g : Ticks.tick (Duo.span S T i) ≤ s.U i + 2 :=
    (Ticks.mono p w).trans_eq (Ticks.exact_level _)
  have y := Dial.bounds f mi (show 0 < Duo.span S T i from p)
  have t : D₀[i]+f.q i ≤ Ticks.tick (f.t i) := (f.raised mi).1
  have := right s mi
  have := f.enough mi
  omega

end
end Voronoi.Gain
