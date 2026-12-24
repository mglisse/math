import Voronoi.Partner.Station

/-!
# A common sign allows the favorable ordering at either end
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

def color (f : Model S p) (i : Finset S.label) (e : Bool) :=
  decide (0 ≤ along f e i)

def Aligned (f : Model S p) (I : Finset (Finset S.label)) :=
  ∀ i ∈ I, ∀ j ∈ I, color f i = color f j

theorem select (f : Model S p) (I : Finset (Finset S.label)) :
    Sight.Select I 16 (Aligned f) := by
  apply Sight.select ((card_le_univ (I.image (color f))).trans (by norm_num))
  exact fun _ _ _ l => l

theorem direction (v : color f i = color f j) (e : Bool) :
    0 ≤ along f e i ↔ 0 ≤ along f e j := by
  simpa [color] using congrFun v e

theorem ordered (v : color f i = color f j) (w : f.R.atEnd e i = f.R.atEnd e j) :
    0 ≤ step f e i j * along f e i ∨ 0 ≤ step f e j i * along f e j := by
  have b : step f e j i = -step f e i j := by
    unfold step Travel.step
    rw [w,neg_sub]
  rw [b]
  rcases le_total 0 (step f e i j) with l|l <;> by_cases z : 0 ≤ along f e i
  · exact .inl (mul_nonneg l z)
  · exact .inr (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr l)
      (le_of_not_ge (mt (direction v e).mpr z)))
  · exact .inr (mul_nonneg (neg_nonneg.mpr l) ((direction v e).mp z))
  exact .inl (mul_nonneg_of_nonpos_of_nonpos l (le_of_not_ge z))

theorem band (a : Rings.Near f true e K i j) (v : Place f I O) (mi : i ∈ I) (mj : j ∈ I)
    (u : ∀ i ∈ I, Big f i) (z : Aligned f I) :
    Guard.band S i = Guard.band S j := by
  rcases ordered (z _ mi _ mj) a.calm.left with d|d
  · exact (pair a v mi mj (u _ mi)).band d
  exact ((pair a.symm v mj mi (u _ mj)).band d).symm

end
end Voronoi.Partner
