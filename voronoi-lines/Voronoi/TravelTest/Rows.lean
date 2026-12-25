import Voronoi.TravelBands.Bound
import Voronoi.TravelRate.Estimate
import Voronoi.MotionBound.Estimate

/-!
# Rows of thin marks at separated radii
-/

namespace Voronoi.TravelTest

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder Breadth Travel Synchrony
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {S : Sample R3 χ} {F : S.label → S.label → Prop}
variable {U : R3} {b n m q h k B : ℕ} {T A : ℝ} {a : Bool} {σ : Bool → Bool}
variable {x y : S.label} {I J : Finset S.label} {e f : Edges F}
variable {V : ℕ → Motion χ} {E : Finset (S.label × S.label)}

structure Rows (S : Sample R3 χ) (T : ℝ) (U : R3) (F : S.label → S.label → Prop)
    (n : ℕ) : Prop where
  thin : Travel.Thin S T
  cap : Cap S U
  rows : ∃ L : Fin n → Finset (Finset S.label),
    (∀ ⦃i j⦄, i < j → ∀ A ∈ L i, ∀ B ∈ L j,
      Pace S T A B ∧ 10000000000000000*S.r A ≤ S.r B) ∧
    ∀ x y, F x y → ∀ i, ∃ A ∈ L i, S.Hit A x y

theorem Rows.shrink (p : Rows S T U F n) (l : b ≤ n) : Rows S T U F b := by
  obtain ⟨A,u,v⟩ := p.rows
  exact ⟨p.thin,p.cap,fun i => A (i.castLE l),
    fun i j h => u (show i.castLE l < j.castLE l from h),fun x y g i => v x y g _⟩

def length (V : Motion χ) (m h : ℕ) :=
  Fintype.card (Bool → Bool)*TravelBands.need V m h+1

def price (V : Motion χ) (B m h : ℕ) :=
  16*(Fintype.card (Bool → Bool)^(length V m h)*TravelBands.cost V B m h)

end
end Voronoi.TravelTest
