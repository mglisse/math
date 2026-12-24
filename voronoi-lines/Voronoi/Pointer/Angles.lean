import Voronoi.Pointer.Sense

/-!
# The four choices of frame and signed direction
-/

namespace Voronoi.Pointer

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {depth₀ : ℕ}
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
open Batch Propagation
variable {b : Frame R3} {zone : Zone} {α₁ ε₁ ε₂ γ₁ γ₂ ξ₁ t₁ t₂ : ℝ}
variable {h N L₀ K₀ B k : ℕ} {u v : ℕ → ℕ}
variable {r₁' : Finset S.label → s.Cell} {J₁ : Finset (Finset S.label)}
variable {name : Finset S.label → ℕ}

structure Setting (f : Model S p) (I : Finset (Finset S.label))
    (zone : Zone) (b : Frame R3) (ε : ℝ) : Prop where
  caps : Stations.Caps S b
  sign : |ε| = 1
  points : ∀ i ∈ I, ∀ e, 0 ≤ orient ε e * Steering.coord b (vector f e i)
  reads : zone ≠ .low → ∀ i ∈ I, ∀ e, angle f i ≤ 2*(orient ε e * reading f e i)

theorem Setting.sub (x : Setting f I zone b ε) (j : J₁ ⊆ I) :
    Setting f J₁ zone b ε :=
  ⟨x.caps,x.sign,fun _ m => x.points _ (j m),fun z _ m => x.reads z _ (j m)⟩

def axes (b : Frame R3) (a : Bool) := if a then b else b.flip
def sense (a : Bool) : ℝ := if a then 1 else -1

theorem positive_sense (x : ℝ) : 0 ≤ sense (decide (0 ≤ x)) * x := by
  by_cases h : 0 ≤ x
  · simpa only [sense,decide_eq_true h,if_true,one_mul] using h
  simpa only [sense,decide_eq_false h,Bool.false_eq_true,if_false,neg_one_mul] using
    neg_nonneg.mpr (not_le.mp h).le

theorem sense_abs (a : Bool) : |sense a| = 1 := by cases a <;> norm_num [sense]

theorem selected (f : Model S p) (b : Frame R3) (ε : ℝ) (i : Finset S.label)
    (a : Bool) (x : a = decide (0 ≤ ε * Steering.coord b (vector f false i))) (e : Bool) :
    0 ≤ orient ε e * Steering.coord (axes b a) (vector f e i) := by
  have t : 0 ≤ ε * Steering.coord (axes b a) (vector f false i) := by
    cases a
    · have h := not_le.mp (of_decide_eq_false x.symm)
      change 0 ≤ ε * inner ℝ (vector f false i) (-b.e)
      rw [inner_neg_right,mul_neg,neg_nonneg]
      exact h.le
    exact of_decide_eq_true x.symm
  cases e
  · exact t
  change 0 ≤ (-ε) * Steering.coord (axes b a) (vector f (!false) i)
  rw [back,Steering.coord,inner_neg_left,neg_mul_neg]
  exact t

end
end Voronoi.Pointer
