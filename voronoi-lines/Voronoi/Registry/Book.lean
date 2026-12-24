import Voronoi.Registry.Short
import Voronoi.Inset.Lists

/-!
# Coordinating the three lists
-/

namespace Voronoi.Registry

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {S : Sample R3 χ} {P : Angles χ} {p : Plot.Parameters χ}
variable {V : ℕ → Motion χ} {f g x y : ℕ → ℕ} {u v : ℕ → ℕ}
variable {D k n m b h F : ℕ} {c ε η J K R : ℝ}
open Tier

open Plot Batch Inset

theorem normals (b : Tier.Rate .height 0 p.angles.labels) :
    ∃ u, Tier.Rate .height 2 u ∧
      ∀ {S : Sample R3 χ} {f : Model S p} {s : Scene f}
        {I : Finset (Finset S.label)} {zone K₀ n},
      Listed s I zone K₀ n → zone ≠ .low →
        ∃ key, Lists s I key K₀ (K₀*u (levels S.n)) := by
  obtain ⟨v,a,q⟩ := short b
  obtain ⟨u,h,r⟩ := normal χ
  refine ⟨_,a.add h,?_⟩
  intro S f s I zone K₀ n c d
  obtain ⟨key,y⟩ := book c d
  exact ⟨key,y,enlarge (q c y) (Nat.mul_le_mul_left _ (Nat.le_add_right ..)),
    fun e => enlarge (r c e) (Nat.mul_le_mul_left _ (Nat.le_add_left ..))⟩

end
end Voronoi.Registry
