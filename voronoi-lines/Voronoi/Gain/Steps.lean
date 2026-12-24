import Voronoi.Gain.Aspect

/-!
# Accumulating the unused part of the aspect along one edge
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
variable {a₃ : Fin n → Finset S.label}

structure Path (s : Scene f) (T : ℝ) (r : Fin n → Finset S.label) : Prop where
  mem : ∀ i, r i ∈ S.M
  low : ∀ i, T ≤ scaleAt s (r i)
  advance : ∀ ⦃i j⦄, i < j → f.t (r i) ≤ scaleAt s (r j)

namespace Path
variable (b : Path s T a₃)
include b

theorem gain (small : ∀ i, S.d (a₃ i) ≤ T) (k : ℕ) (l : r₀.val+k = r₁.val) :
    f.q (a₃ r₀)*k ≤ 2500*(Ticks.tick (f.t (a₃ r₁))-Ticks.tick (f.t (a₃ r₀))) := by
  induction k generalizing r₁ with
  | zero =>
    have w : r₀ = r₁ := Fin.ext l
    simp [w]
  | succ k ih =>
    let j : Fin n := ⟨r₀.val+k,by omega⟩
    have v : j < r₁ := Fin.lt_def.mpr (by unfold j; dsimp; omega)
    have h : r₀ < r₁ := Fin.lt_def.mpr (by omega)
    have a := step s (b.mem r₀) (b.mem r₁) (b.low r₀) (small _) (b.advance h)
    have d := Ticks.mono (f.pt (b.mem j)) (b.advance v)
    unfold scaleAt at d
    rw [s.outer (b.mem r₁),Ticks.exact_level] at d
    have := ih (r₁:=j) rfl
    have := left s (b.mem r₁)
    rw [Nat.cast_succ,mul_add,mul_one]
    omega

theorem enough (small : ∀ i, S.d (a₃ i) ≤ T) (l : r₀.val+10000 ≤ r₁.val) :
    Dial.cost f (a₃ r₀) (Duo.span S T (a₃ r₀)) ≤ f.t (a₃ r₁) := by
  let j : Fin n := ⟨r₀.val+10000,by omega⟩
  have v := b.gain (r₀:=r₀) (r₁:=j) small 10000 rfl
  norm_num only [Nat.cast_ofNat] at v
  have w := cost s (b.mem r₀) (b.low r₀)
  have := f.enough (b.mem r₀)
  have z : Ticks.tick (Dial.cost f (a₃ r₀) (Duo.span S T (a₃ r₀))) < Ticks.tick (f.t (a₃ j)) := by
    omega
  apply (Ticks.less (f.pt (b.mem _)) z).le.trans
  rcases (show j ≤ r₁ from l).eq_or_lt with k|k
  · rw [k]
  exact (b.advance k).trans (s.travel (b.mem _)).2

end Path

end
end Voronoi.Gain
