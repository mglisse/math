import Voronoi.NormalLists.Union

/-!
# A point near one of the three contacts for every requested pair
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

theorem charge {u : ℕ → ℕ} (a : Tier.Rate .height 1 u) :
    Tier.Rate .height 1 (fun h => Spots.bill (u h)) :=
  (Rate.const _).mul ((((Rate.const _).mul a).mul
    (.const _)).mul ((Rate.const _).add ((Rate.const _).mul
      ((Rate.const _).mul a))))

theorem lists (d : ℕ) :
    ∃ u, Tier.Rate .height 1 u ∧ ∀ S : Sample R3 (some d), (∀ i ∈ S.M, i.card = 3) →
      ∃ H : Finset ((S.label × S.label) × R3),
        H.card ≤ (support S.M).card * u (levels S.n) ∧ Good S S.M (points S) (1/2) H := by
  obtain ⟨B,h⟩ := Spatial.packing R3 8
  obtain ⟨D,s⟩ := Spatial.packing R3 (2*16^4+2)
  obtain ⟨F,u⟩ := Spatial.packing R3 (200*(4*16^4)+2)
  obtain ⟨v,e,t⟩ := SpotLists.paid d
  refine ⟨_,(Rate.const (Fintype.card (Palette B 4 D))).mul (charge e),?_⟩
  exact fun S three => collected S h s u (by norm_num) three (t _ _ le_rfl)

end
end Voronoi.NormalLists
