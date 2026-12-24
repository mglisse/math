import Voronoi.Spots.Disjoint

/-!
# Uncolored lists on the set of unordered pairs
-/

namespace Voronoi.Spots

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Anchors
open scoped Classical
noncomputable section

variable {α : Type} [Fintype α] [LinearOrder α]
variable {L : α → Site R3} {M U V : Finset (Finset α)} {X : Finset α → R3}
variable {i j : Finset α} {ε : ℝ} {a b k n r : ℕ} {e : α × α}


structure Serves (L : α → Site R3) (M : Finset (Finset α))
    (X : Finset α → R3) (ε : ℝ) (H : Finset ((α × α) × R3)) : Prop where
  actual : ∀ t ∈ H, ∃ i ∈ M, t.1 ∈ two i ∧ t.2 ∈ cloud L X i
  covers : ∀ i ∈ M, ∀ e ∈ two i, ∃ z, (e,z) ∈ H ∧ z ∈ halo L X ε i

theorem sorted {u : ℕ → ℕ} (p : 1 ≤ Fintype.card α) (sk : Skew L)
    (test : Test (ε/2) u) (w : ∀ i ∈ M, i.card = 3 ∧ Exact L i (X i)) (pos : 0 < ε) :
    ∃ H, H.card ≤ (support M).card * (27*256*u (levels (Fintype.card α))) ∧ Serves L M X ε H := by
  letI : Nonempty α := Fintype.card_pos_iff.mp p
  let d := fun i => Spatial.width (cloud L X i)
  obtain ⟨B,h,c,f,g,l⟩ := greedy M d two (halo L X (ε/2))
    (fun i m => halo_size (by positivity) _ _ (w _ m).1)
  have size := (disjoint (X:=X) p sk test (fun i m => w _ (h m)) g l).trans
    (Nat.mul_le_mul_left 256 (Nat.mul_le_mul_right _ (card_le_card (support_mono h))))
  let P := fun i => two i ×ˢ cloud L X i
  refine ⟨B.biUnion P,?_,?_,?_⟩
  · have b (i) (m : i ∈ B) : (P i).card ≤ 27 := by
      unfold P two cloud
      rw [card_product]
      refine (Nat.mul_le_mul (card_filter_le _ _) card_image_le).trans ?_
      rw [card_product,(w i (h m)).1]
    exact (Storage.union_card_le _ _ b).trans
      ((Nat.mul_le_mul_right _ size).trans_eq (by ring))
  · intro t m
    obtain ⟨i,a,b⟩ := mem_biUnion.mp m
    exact ⟨i,h a,mem_product.mp b⟩
  intro i m e b
  obtain ⟨j,t,a,y,z,v,u⟩ := c i m e b
  obtain ⟨x,b,c⟩ := reach pos y v u
  exact ⟨x,mem_biUnion.mpr ⟨j,t,mem_product.mpr ⟨a,b⟩⟩,c⟩

end
end Voronoi.Spots
