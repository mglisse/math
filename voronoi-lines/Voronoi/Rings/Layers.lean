import Voronoi.Peak.Join

/-!
# Separated ranges for finitely many readings
-/

namespace Voronoi.Rings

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
variable {κ₁ : Type} {tag : Finset S.label → κ₁} {h : ℕ}
variable {I₁ : Finset (Finset S.label)} {b : Option Bool}

/-- Separated rows admit actual separated ranges. The extremal
readings can come from different edges in one row. -/
theorem layers {α : Type} [Fintype α] [Nonempty α]
    {g : Fin n → α → ℝ} (pos : ∀ i x, 0 < g i x)
    (apart : ∀ i j, i < j → ∀ x y, K * g i x < g j y) :
    ∃ a z : Fin n → ℝ, (∀ i, 0 < a i) ∧ (∀ i, a i ≤ z i) ∧
      (∀ ⦃i j⦄, i < j → K*z i < a j) ∧ ∀ i x, g i x ∈ Set.Icc (a i) (z i) := by
  choose l _ hl using fun i => exists_min_image univ (g i) univ_nonempty
  choose r _ hr using fun i => exists_max_image univ (g i) univ_nonempty
  exact ⟨fun i => g i (l i),fun i => g i (r i),fun i => pos i _,
    fun i => hl i _ (mem_univ _),fun i j m => apart i j m _ _,
    fun i x => ⟨hl i _ (mem_univ _),hr i _ (mem_univ _)⟩⟩

/-- All three contacts are separated from the origin. -/
def Distant (S : Sample R3 χ) (O : R3) (i : Finset S.label) :=
  ∀ x ∈ i, S.d i ≤ 100 * dist (S.Q i x) O

def Close (f : Model S p) (O : R3) (i : Finset S.label) :=
  dist (f.pos i) O ≤ 100*S.d i

theorem upper (mi : i ∈ S.M) (h : Close f O i) (m : x ∈ i) :
    dist (S.Q i x) O ≤ 101*S.d i := by
  have v : dist (S.Q i x) (f.pos i) ≤ S.d i :=
    (S.s.mark _ mi).spread _ m _ (role f mi false)
  unfold Close at h
  linarith only [v,h,dist_triangle (S.Q i x) (f.pos i) O]

def color (S : Sample R3 χ) (i : Finset S.label) : Fin 16 :=
  ⟨(Model.diam (S:=S) i%16).toNat,by omega⟩

theorem apart (mi : i ∈ S.M) (mj : j ∈ S.M)
    (c : color S i = color S j) (l : D₀[i] < D₀[j]) :
    10^7*S.d i < S.d j := by
  have e := congrArg Fin.val c
  simp only [color] at e
  apply Ticks.jump (S.positive_d _ mi) (S.positive_d _ mj)
    (by norm_num [Ticks.pow16] : (10:ℝ)^7 ≤ Ticks.pow16 7)
  unfold Model.diam at *
  omega

end
end Voronoi.Rings
