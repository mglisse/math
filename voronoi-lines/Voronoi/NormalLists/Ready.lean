import Voronoi.NormalLists.Book
import Voronoi.Merger.Test

/-!
# Preparing the stable lists for the last interval count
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

open Iris

theorem ready (cfg : StationRows.Setup d b J H G δ) (pc : p.c ≤ δ) (m : ℕ) :
    ∃ u, Tier.Rate .height 1 u ∧ Merger.Ready p m u := by
  obtain ⟨u,x,v⟩ := normals cfg pc
  refine ⟨_,x,?_⟩
  intro S f s I K₀ n y q
  apply (select y.mem f q m).map
  rintro J j _ ⟨g,c⟩
  obtain ⟨key,w⟩ := v (y.sub j) (by decide)
  obtain ⟨t,a,h⟩ := rows c w
  exact ⟨g,key,t,a,c,h⟩

end
end Voronoi.NormalLists
