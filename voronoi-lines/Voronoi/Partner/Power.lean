import Voronoi.Rings.Small
import Voronoi.Nesting.Test

/-!
# A single power controls the short partner test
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

/-- A tenth power of the aspect ratio, rounded with room to spare
on each side. The ninth power lies below the travel scale in
Section 9. The seventh absorbs the turn in Section 10. -/
def factor (f : Model S p) (i : Finset S.label) :=
  Ticks.pow16 (f.q i / 10 - 100)

theorem pos (f : Model S p) (i : Finset S.label) : 0 < factor f i := Ticks.pos _

theorem large (f : Model S p) (mi : i ∈ S.M) : 10^10 ≤ factor f i := by
  apply (by norm_num [Ticks.pow16] : (10:ℝ)^10 ≤ Ticks.pow16 10).trans
  apply Ticks.grow
  have := f.enough mi
  omega

theorem lower (f : Model S p) (mi : i ∈ S.M) :
    reach f i 650 ≤ factor f i ^ 7 * S.d i := by
  have v := Ticks.pow (pos f i) 7
  have w := Ticks.mul (pow_pos (pos f i) 7) (S.positive_d _ mi)
  have := f.enough mi
  unfold factor at v
  rw [Ticks.exact_level] at v
  norm_num only [Nat.cast_ofNat] at v
  apply Ticks.above (mul_pos (pow_pos (pos f i) _) (S.positive_d _ mi))
  unfold factor at *
  unfold level Model.diam
  omega

theorem upper (f : Model S p) (mi : i ∈ S.M) :
    factor f i ^ 9 * S.d i ≤ reach f i 900 := by
  have v := Ticks.pow (pos f i) 9
  have w := Ticks.mul (pow_pos (pos f i) 9) (S.positive_d _ mi)
  have := f.enough mi
  unfold factor at v
  rw [Ticks.exact_level] at v
  norm_num only [Nat.cast_ofNat] at v
  apply (Ticks.upper _).le.trans
  apply Ticks.grow
  unfold factor at *
  unfold level Model.diam
  omega

theorem short (f : Model S p) (mi : i ∈ S.M) :
    reach f i 40 ≤ factor f i * S.d i := by
  apply Ticks.above (mul_pos (pos f i) (S.positive_d _ mi))
  unfold factor level Model.diam
  rw [Ticks.shift _ (S.positive_d _ mi)]
  have := f.enough mi
  omega

end
end Voronoi.Partner
