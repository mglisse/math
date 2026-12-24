import Voronoi.Shadow.Records

/-!
# The possible third labels for a specified pair
-/

namespace Voronoi.Links

open Finset Filter Exponent Exponent.Count Nearest Arbitrary Shadow Germ
open scoped Classical Topology
noncomputable section

variable {α : Type} [LinearOrder α] [Fintype α] {L : α → Site R3}
variable {M U F G : Finset (Finset α)} {S T W : Finset α}
variable {X : Finset α → R3} {c : α → Fin 4} {e : α × α} {i j k l : α}
variable {n m d r s p h : ℕ} {f : ℕ → ℕ}

def link (M : Finset (Finset α)) (e : α × α) :=
  univ.filter fun k => k ≠ e.1 ∧ k ≠ e.2 ∧ ∃ W ∈ M, e ∈ two W ∧ k ∈ W

theorem mem_link (w : W ∈ M) (x : e ∈ two W) (h : k ∈ W) (a : k ≠ e.1) (b : k ≠ e.2) :
    k ∈ link M e := mem_filter.mpr ⟨mem_univ _,a,b,W,w,x,h⟩

theorem link_bound (M : Finset (Finset α)) (e : α × α) :
    (link M e).card ≤ (occurrences (triples M) e).card := by
  apply card_le_card_of_injOn (fun k => {k,e.1,e.2})
  · intro k m
    obtain ⟨_,u,v,W,w,x,h⟩ := mem_filter.mp (show k ∈ link M e from m)
    obtain ⟨a,b,c⟩ := mem_two.mp x
    exact mem_occurrences.mpr
      ⟨mem_triples.mpr ⟨W,w,insert_subset h (insert_subset a (singleton_subset_iff.mpr b)),by simp [u,v,c.ne]⟩,mem_two.mpr ⟨by simp,by simp,c⟩⟩
  · intro i u j _ q
    obtain ⟨_,a,b,_⟩ := mem_filter.mp (show i ∈ link M e from u)
    change ({i,e.1,e.2} : Finset α) = {j,e.1,e.2} at q
    have m : i ∈ ({j,e.1,e.2} : Finset α) := by rw [← q]; simp
    simpa [a,b] using m

theorem total (M : Finset (Finset α)) :
    ∑ e ∈ support M, (link M e).card ≤ 9 * (triples M).card :=
  (sum_le_sum (fun e _ => link_bound M e)).trans incidence

theorem short (M : Finset (Finset α)) (e : α × α) : (link M e).card ≤ Fintype.card α :=
  card_le_univ _

end
end Voronoi.Links
