import Voronoi.Partner.Ratios

/-!
# The width and projected length of the old chord
-/

namespace Voronoi.Partner

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y z : S.label}
variable {N O Z X Y U : R3} {d r c θ τ ε δ σ A B C D E T K M R ρ κ η J L : ℝ}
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
open Bend
variable {big : Bool}
open Rings

def along (f : Model S p) (e : Bool) (i : Finset S.label) :=
  Nesting.along S i (f.R.atEnd e i) (f.R.atEnd (!e) i)

theorem len (f : Model S p) (i : Finset S.label) (e : Bool) :
    ShortPairs.length S i (f.R.atEnd e i) (f.R.atEnd (!e) i) = f.len i := by
  cases e
  · rfl
  exact norm_sub_rev ..

theorem wide (f : Model S p) (i : Finset S.label) (e : Bool) :
    Powers.width S i (f.R.atEnd e i) (f.R.atEnd (!e) i) = f.width i := by
  cases e
  · rfl
  exact max_comm ..

theorem tilt (f : Model S p) (i : Finset S.label) (e : Bool) :
    ‖(S.L (f.R.atEnd (!e) i)).u-(S.L (f.R.atEnd e i)).u‖ = f.sigma i := by
  cases e
  · rfl
  exact norm_sub_rev ..

theorem width_zero (f : Model S p) (i : Finset S.label) : 0 ≤ f.width i :=
  (norm_nonneg _).trans (le_max_left ..)

theorem width (mi : i ∈ S.M) (h : Big f i) :
    10^8*f.width i * factor f i^9 ≤ f.len i := by
  apply le_of_mul_le_mul_right _ (S.positive_d _ mi)
  have w := mul_le_mul_of_nonneg_left (upper f mi)
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 10^8) (width_zero f i))
  linarith only [w,Bend.width mi h]

theorem slope (mi : i ∈ S.M) (h : Big f i) :
    10^8*f.sigma i*factor f i^9*S.d i ≤ f.len i := by
  rw [mul_assoc _ (factor f i^9)]
  exact (mul_le_mul_of_nonneg_left (upper f mi)
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 10^8) (f.ps mi).le)).trans (leave mi h)

theorem projected (mi : i ∈ S.M) (h : Big f i) (e : Bool) :
    |along f e i| ≤ f.len i ∧ f.len i ≤ 2*|along f e i| := by
  have v := Nesting.short S i (f.R.atEnd e i) (f.R.atEnd (!e) i)
  have l := Nesting.lost S i (f.R.atEnd e i) (f.R.atEnd (!e) i)
  rw [len] at v l
  rw [wide] at l
  have t := one_le_pow₀ (n:=9) (by linarith only [large f mi] : 1 ≤ factor f i)
  exact ⟨v,by unfold along; linarith only [l,width mi h,width_zero f i,
    mul_le_mul_of_nonneg_right t (width_zero f i)]⟩

end
end Voronoi.Partner
