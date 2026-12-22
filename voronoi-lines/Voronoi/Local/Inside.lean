import Voronoi.Local.Rows

/-!
# Consequences of a gap on a single branch
-/

namespace Voronoi.Local

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {S : Sample R3} {i j k l : Finset S.label} {x y u z z' x' y' : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ m : ℕ} {P : Angles} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {a t h w p g : Finset S.label → ℝ}
variable {f : ℕ → ℕ} {root : Finset S.label → Finset S.label}
open Breadth Paths
variable {tag : Keys S n} {axis : Fin n → R3}
variable {b : Frame R3} {B₁ B₂ : Site R3} {D₀ : R3} {α β γ : ℝ}
variable {A₀ : Finset R3} {C₀ : Finset S.label → Finset R3} {r₀ : Finset S.label → ℕ}
variable {F₀ : Finset (Finset S.label)} {o : Finset S.label → Finset S.label}
open Stations

namespace Region
variable (v : Region P S c ε η J δ a t C₀ r₀)
include v

theorem jump (mi : i ∈ S.M) (_mj : j ∈ S.M) (e : stepsize S t J δ i j) :
    10000000000000000*t i ≤ δ*S.d j := by
  unfold stepsize at e
  linarith only [e,mul_le_mul_of_nonneg_right v.setup.high (v.pt _ mi).le,v.pt _ mi]

theorem far (mi : i ∈ S.M) (mj : j ∈ S.M) (e : stepsize S t J δ i j) :
    10000000000000000*t i ≤ S.d j :=
  (v.jump mi mj e).trans
    (mul_le_of_le_one_left (S.positive_d _ mj).le (v.low.trans v.setup.hc))

theorem limit (mi : i ∈ S.M) (mj : j ∈ S.M) (e : stepsize S t J δ i j) :
    4*t i ≤ row S j := by
  linarith only [v.far mi mj e,(limits mj).2,v.pt _ mi]

theorem short (mi : i ∈ S.M) (mj : j ∈ S.M) (e : stepsize S t J δ i j) :
    S.d i ≤ (η/100000)*row S j := by
  have g : δ*S.d j ≤ η*(2*row S j) := mul_le_mul v.low (limits mj).2
    (S.positive_d _ mj).le v.setup.ph.le
  linarith only [v.jump mi mj e,v.toOrdinary.le mi,v.pt _ mi,g]

theorem between (mi : i ∈ S.M) (mj : j ∈ S.M) (sub : C₀ i ⊆ C₀ j)
    (lt : r₀ j < r₀ i) : stepsize S t J δ i j := by
  obtain ⟨X,h⟩ := v.layers.nonempty _ mi
  exact v.layers.apart mi mj h (sub h) lt

theorem offer (mi : i ∈ S.M) (mj : j ∈ S.M) (sub : C₀ i ⊆ C₀ j)
    (eq : r₀ i = r₀ j) : Falling.left P S j ≤ t i := by
  obtain ⟨X,h⟩ := v.layers.nonempty _ mi
  exact v.layers.together _ mi _ mj h (sub h) eq

theorem one (mi : i ∈ S.M) (mj : j ∈ S.M)
    (hi : row S i ∈ Set.Icc D (2*D)) (hj : row S j ∈ Set.Icc D (2*D)) :
    row S i = row S j := by
  rcases lt_trichotomy (row S i) (row S j) with l|l|l
  · linarith only [v.rows _ mi _ mj l,hi.1,hj.2,pos S i]
  · exact l
  linarith only [v.rows _ mj _ mi l,hj.1,hi.2,pos S j]

end Region

end
end Voronoi.Local
