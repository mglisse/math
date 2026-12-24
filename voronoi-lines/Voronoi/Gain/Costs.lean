import Voronoi.Gain.Steps

/-!
# Changing edges after a fixed number of steps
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

theorem big (mi : i ∈ S.M) (h : T ≤ S.d i) (f : Model S p) :
    Dial.cost f i (Duo.span S T i) ≤ 400*f.t i := by
  have v := S.positive_d _ mi
  have u : Duo.span S T i ≤ 20*S.d i :=
    max_le (by linarith only [v]) (by linarith only [h])
  apply (Dial.mono f mi (v.le.trans (le_max_left ..)) u).trans
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos v)
  rw [Dial.exact f mi]
  exact le_of_eq (by ring)

namespace Path
variable (b : Path s T a₃)
include b

theorem single (tag : (∀ i, S.d (a₃ i) ≤ T) ∨ ∀ i, T ≤ S.d (a₃ i))
    (l : r₀.val+10000 ≤ r₁.val) :
    Dial.cost f (a₃ r₀) (Duo.span S T (a₃ r₀)) ≤ 400*f.t (a₃ r₁) := by
  rcases tag with h|h
  · linarith only [b.enough h l,f.pt (b.mem r₁)]
  have g : r₀ < r₁ := Fin.lt_def.mpr (by omega)
  apply (big (b.mem _) (h _) f).trans
  exact mul_le_mul_of_nonneg_left ((b.advance g).trans (s.travel (b.mem _)).2) (by norm_num)

theorem cross (tag : (∀ i, S.d (a₃ i) ≤ T) ∨ ∀ i, T ≤ S.d (a₃ i))
    (l : r₀.val+10001 ≤ r₁.val) (mj : j ∈ S.M) (u : scaleAt s (a₃ r₁) ≤ scaleAt s j) :
    Duo.Gap f T (a₃ r₀) j := by
  let k : Fin n := ⟨r₀.val+10000,by omega⟩
  have v := b.single (r₀:=r₀) (r₁:=k) tag le_rfl
  have a : k < r₁ := Fin.lt_def.mpr (by unfold k; dsimp; omega)
  have w : f.t (a₃ k) ≤ (s.far j).radius := (b.advance a).trans u
  have z := s.upper mj
  norm_num at z
  unfold Duo.Gap
  linarith only [v,w,z,(s.far j).pos]

end Path

end
end Voronoi.Gain
