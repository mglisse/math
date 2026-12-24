import Voronoi.Exponent.MarkTrace

/-!
# A pair of small degree in the family of three element subsets
-/

namespace Voronoi.Shadow

open Finset Exponent Exponent.Count
open scoped Classical
noncomputable section

variable {α : Type} [LinearOrder α] {M U : Finset (Finset α)}
variable {m n d k : ℕ} {S T V : Finset α} {e : α × α}

/-- The lower shadow at level three. -/
def triples (M : Finset (Finset α)) := M.biUnion fun S => S.powersetCard 3

theorem mem_triples : T ∈ triples M ↔ ∃ S ∈ M, T ⊆ S ∧ T.card = 3 := by
  simp only [triples,mem_biUnion,mem_powersetCard]

theorem supported : support (triples M) ⊆ support M := by
  intro e h
  obtain ⟨T,ht,t⟩ := mem_biUnion.mp h
  obtain ⟨S,hs,g,_⟩ := mem_triples.mp ht
  obtain ⟨a,b,c⟩ := mem_two.mp t
  exact mem_biUnion.mpr ⟨S,hs,mem_two.mpr ⟨g a,g b,c⟩⟩

theorem incidence :
    ∑ e ∈ support M, (occurrences (triples M) e).card ≤ 9 * (triples M).card := by
  have B (T) (h : T ∈ triples M) :
      ∑ e ∈ support M, (if e ∈ two T then 1 else 0 : ℕ) ≤ 9 := by
    obtain ⟨S,_,_,v⟩ := mem_triples.mp h
    rw [sum_boole]
    have w : (support M).filter (· ∈ two T) ⊆ T ×ˢ T := by
      intro e me
      obtain ⟨a,b,_⟩ := mem_two.mp (mem_filter.mp me).2
      exact mem_product.mpr ⟨a,b⟩
    simpa only [Nat.cast_id,card_product,v] using card_le_card w
  have p := sum_le_sum B
  rw [sum_comm] at p
  simpa only [sum_boole,Nat.cast_id,occurrences,sum_const,smul_eq_mul,mul_comm] using p

theorem choose_pair (four : ∀ S ∈ M, S.card = 4) (ne : M.Nonempty)
    (bound : (triples M).card ≤ d * (support M).card) :
    ∃ e ∈ support M, (occurrences (triples M) e).card ≤ 9*d := by
  have p : (support M).Nonempty := by
    obtain ⟨S,hs⟩ := ne
    obtain ⟨x,hx,y,hy,u⟩ := one_lt_card.mp (show 1 < S.card by rw [four _ hs]; decide)
    rcases u.lt_or_gt with t|t
    · exact ⟨(x,y),mem_biUnion.mpr ⟨_,hs,mem_two.mpr ⟨hx,hy,t⟩⟩⟩
    exact ⟨(y,x),mem_biUnion.mpr ⟨_,hs,mem_two.mpr ⟨hy,hx,t⟩⟩⟩
  by_contra! h
  have lt := sum_lt_sum_of_nonempty p h
  have g := lt.trans_le (incidence.trans (Nat.mul_le_mul_left 9 bound))
  simp only [sum_const,smul_eq_mul] at g
  exact g.ne (by ring)

end
end Voronoi.Shadow
