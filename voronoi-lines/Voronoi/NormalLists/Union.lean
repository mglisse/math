import Voronoi.NormalLists.One

/-!
# Summing over the constant number of colors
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

theorem collected (S : Sample R3 (some d)) (p : Spatial.Packing R3 8 B)
    (q : Spatial.Packing R3 (2*16^4+2) D)
    (pack : Spatial.Packing R3 (200*(4*16^4)+2) F) (large : 512 ≤ 16^4 * ε)
    (three : ∀ i ∈ S.M, i.card = 3)
    (z : SpotLists.Paid d (levels S.n) n) :
    ∃ H : Finset ((S.label × S.label) × R3),
      H.card ≤ (support S.M).card * (Fintype.card (Palette B 4 D) * bill n) ∧
        Good S S.M (points S) ε H := by
  have full (i) (m : i ∈ S.M) : (feet S i).Nonempty := by
    obtain ⟨x,hx⟩ := card_pos.mp (by rw [three _ m]; decide : 0 < i.card)
    exact ⟨_,mem_feet hx⟩
  have sub (i) (m : i ∈ S.M) : feet S i ⊆ points S :=
    fun z hz => mem_biUnion.mpr ⟨i,m,hz⟩
  have pos (i) (m : i ∈ S.M) : 0 < Spatial.width (feet S i) :=
    (exact_width m).symm ▸ S.positive_d _ m
  obtain ⟨c,u⟩ := SpotLists.layouts p q pack large full sub pos
  choose L g using u
  choose H size hit using fun a => one_color (S:=S) (L a)
    (fun i m => sub i (mem_filter.mp m).1) (filter_subset _ _)
    (fun i m => three i (mem_filter.mp m).1) (g a) z
  refine ⟨univ.biUnion H,?_,?_⟩
  · refine (Storage.union_card_le _ _ (fun j _ => size j)).trans_eq ?_
    rw [card_univ]
    ring
  intro i m x hx y hy d
  obtain ⟨w,mw,e,g⟩ := hit (c i) i (mem_filter.mpr ⟨m,rfl⟩) x hx y hy d
  exact ⟨w,mw,e.imp (fun t => mem_biUnion.mpr ⟨_,mem_univ _,t⟩)
    (fun t => mem_biUnion.mpr ⟨_,mem_univ _,t⟩),g⟩

end
end Voronoi.NormalLists
