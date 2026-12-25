import Voronoi.NormalLists.Long
import Voronoi.InsetRows.Short
import Voronoi.Inset.Lists

/-!
# All three normal lists have the same uniform cost estimate
-/

namespace Voronoi.NormalLists

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder Anchors Spots Tickets Tier
open scoped Classical
noncomputable section

variable {d n m b h L J k q D F B C N : ℕ} {S : Sample R3 (some d)}
variable {ι : Type} {K G ε : ℝ} {a : Bool} {i j : Finset S.label} {u : ι → R3}
variable {I I₁ : Finset (Finset S.label)} {A : Finset R3} {f : Anchors.Grid A}
variable {s : ℕ} {small : s < 4} {flags : ℕ → R3 → Bool}
variable {l : Layout A I (feet S) ε F}
variable {e : Finset S.label → S.label × S.label} {t : Finset S.label → ι}
variable {p : Plot.Parameters (some d)} {a₁ : Trio (Finset S.label) S.label}
variable {H δ : ℝ}

open Plot Batch Inset

theorem normals (cfg : StationRows.Setup d b J H G δ) (pc : p.c ≤ δ) :
    ∃ u, Tier.Rate .height 1 u ∧
      ∀ {S : Sample R3 (some d)} {f : Model S p} {s : Scene f}
        {I : Finset (Finset S.label)} {zone K₀ n},
      Listed s I zone K₀ n → zone ≠ .low →
        ∃ key, Lists s I key K₀ (K₀*u (levels S.n)) := by
  obtain ⟨v,a,q⟩ := InsetRows.short cfg pc
  obtain ⟨u,h,r⟩ := normal d
  refine ⟨_,a.add h,?_⟩
  intro S f s I zone K₀ n c d
  obtain ⟨key,y⟩ := book c d
  exact ⟨key,y,enlarge (q c y) (Nat.mul_le_mul_left _ (Nat.le_add_right ..)),
    fun e => enlarge (r c e) (Nat.mul_le_mul_left _ (Nat.le_add_left ..))⟩

end
end Voronoi.NormalLists
