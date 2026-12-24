import Voronoi.Voyage.Cover

/-!
# How much angular motion is allowed on a short pair
-/

namespace Voronoi.Notches

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {depth₀ : ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y z : S.label}
variable {N O Z X Y U : R3} {d r θ τ ε δ σ A B C D E T K M R ρ κ η J L : ℝ}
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
variable {h L₀ K₀ : ℕ} {u v : ℕ → ℕ}
variable {r₁' : Finset S.label → s.Cell} {J₁ : Finset (Finset S.label)}
open Pointer
variable {big : Bool} {N₁ R₁ : ℤ}
open Scalar
variable {q : Finset S.label → ℤ}

/-- For stability the whole pressure scale is available. -/
def budget (f : Model S p) (zone : Zone) (i : Finset S.label) :=
  if zone = .stable then f.t i else f.H i / 10^90

theorem limit (mi : i ∈ S.M) (x : Uses f zone i) (h : zone ≠ .low) :
    budget f zone i ≤ f.t i := by
  cases zone
  · contradiction
  · have t : f.H i ≤ Batch.cutoff * f.t i := x.2
    change f.H i / 10^90 ≤ f.t i
    unfold Batch.cutoff at t
    linarith only [t,f.pt mi]
  exact le_rfl

theorem leave (mi : i ∈ S.M) (x : Uses f zone i) (h : zone ≠ .low) :
    10^8 * f.sigma i * budget f zone i ≤ f.len i := by
  rw [←f.identity mi]
  have z : 10^8 * budget f zone i ≤ f.H i := by
    cases zone
    · contradiction
    · change 10^8 * (f.H i / 10^90) ≤ f.H i
      linarith only [f.ratio mi]
    change 10^8 * f.t i ≤ f.H i
    change Batch.cutoff * f.t i ≤ f.H i at x
    unfold Batch.cutoff at x
    linarith only [x,f.pt mi]
  linarith only [mul_le_mul_of_nonneg_right z (f.ps mi).le]

theorem cost (mi : i ∈ S.M) (x : Uses f zone i) (h : zone ≠ .low)
    (thin : Thin f margin i) :
    10^8 * f.width i * budget f zone i ≤ S.d i * f.len i := by
  have l := mul_pos (S.positive_d _ mi) (f.pl mi)
  have r : 0 ≤ budget f zone i := by
    have := f.pt mi
    have := f.ratio mi
    unfold budget
    split <;> positivity
  rcases thin with t|t
  · have v := mul_le_mul_of_nonneg_right t.le r
    have w := mul_le_mul_of_nonneg_left (limit mi x h) (mul_pos (f.pa mi) (f.pl mi)).le
    rw [f.group.size _ mi] at l ⊢
    unfold margin at v
    linarith only [l,v,w]
  unfold margin at t
  linarith only [l,mul_le_mul_of_nonneg_right t.le r,
    mul_le_mul_of_nonneg_left (leave mi x h) (S.positive_d _ mi).le]

end
end Voronoi.Notches
