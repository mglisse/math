import Voronoi.Links.Third

/-!
# Weighting a face by the number of its extensions
-/

namespace Voronoi.Links

open Finset Filter Exponent Exponent.Count Nearest Arbitrary Shadow Germ
open scoped Classical Topology
noncomputable section

variable {α : Type} [LinearOrder α] [Fintype α] {L : α → Site R3}
variable {M U F G : Finset (Finset α)} {S T W : Finset α}
variable {X : Finset α → R3} {c : α → Fin 4} {e : α × α} {i j k l : α}
variable {n m d r s p h : ℕ} {f : ℕ → ℕ}

def star (M : Finset (Finset α)) (T : Finset α) := M.filter (T ⊆ ·)

theorem star_le (four : ∀ W ∈ M, W.card = 4) (m : T ∈ triples M) (u : e ∈ two T) :
    (star M T).card ≤ (link M e).card := by
  obtain ⟨_,_,_,q⟩ := mem_triples.mp m
  obtain ⟨a,b,c⟩ := mem_two.mp u
  have sub : star M T ⊆ (link M e).image (fun k => insert k T) := by
    intro W w
    obtain ⟨p,h⟩ := mem_filter.mp w
    have d : (W \ T).card = 1 := by rw [card_sdiff_of_subset h,four _ p,q]
    obtain ⟨k,g⟩ := card_eq_one.mp d
    obtain ⟨r,l⟩ := mem_sdiff.mp (show k ∈ W \ T by rw [g]; simp)
    have z := sdiff_union_of_subset h
    rw [g,singleton_union] at z
    exact mem_image.mpr ⟨k,mem_link p (mem_two.mpr ⟨h a,h b,c⟩) r
      (fun t => l (t.symm ▸ a)) (fun t => l (t.symm ▸ b)),z⟩
  exact (card_le_card sub).trans card_image_le

omit [Fintype α] in
theorem stars_le (M F : Finset (Finset α)) :
    (F.biUnion (star M)).card ≤ ∑ T ∈ F, (star M T).card := card_biUnion_le

/-- Count by layers of positive integer weight. -/
theorem layers {β : Type} (S : Finset β) (g : β → ℕ) (n : ℕ) :
    ∑ h ∈ range n, (S.filter fun x => h < g x).card = ∑ x ∈ S, min n (g x) := by
  have count (h) : (S.filter fun x => h < g x).card =
      ∑ x ∈ S, if h < g x then 1 else 0 := by rw [sum_boole,Nat.cast_id]
  simp_rw [count]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  have sub : (range n).filter (fun h => h < g x) = range (min n (g x)) := by
    ext
    simp
  rw [sum_boole,Nat.cast_id,sub,card_range]

def Light (M F : Finset (Finset α)) (d : ℕ) :=
  F ⊆ triples M ∧ ∀ G ⊆ F, G.card ≤ d*(support G).card

theorem Light.layer (g : Light M F d) (four : ∀ W ∈ M, W.card = 4) (h : ℕ) :
    (F.filter fun T => h < (star M T).card).card ≤
    d*((support M).filter fun e => h < (link M e).card).card := by
  apply (g.2 _ (filter_subset _ _)).trans
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro e l
  obtain ⟨T,m,u⟩ := mem_biUnion.mp l
  obtain ⟨w,p⟩ := mem_filter.mp m
  exact mem_filter.mpr ⟨supported (mem_biUnion.mpr ⟨T,g.1 w,u⟩),
    p.trans_le (star_le four (g.1 w) u)⟩

end
end Voronoi.Links
