import Voronoi.Columns.Groups

/-!
# Local symbols and symbols present in several groups
-/

namespace Voronoi.Columns

open Finset
open scoped Classical
noncomputable section

variable {α : Type} {S T : Finset α} {F G : ℕ → Finset α}
variable {a c : α} {m n h i j k l b r s t u v p q x y d A B : ℕ}

def shared (b : ℕ) (S : Finset α) (G : ℕ → Finset α) :=
  S.filter fun a => ∃ i < b, a ∈ G i ∧ ∃ j < b, a ∈ G j ∧ i < j

def alone (T : Finset α) (G : ℕ → Finset α) (k : ℕ) := G k \ T

def common (T : Finset α) (G : ℕ → Finset α) (k : ℕ) := G k ∩ T

def side (b : ℕ) (G : ℕ → Finset α) (k : ℕ) (P : ℕ → Prop) [DecidablePred P] :=
  (G k).filter fun a => ∃ i < b, P i ∧ a ∈ G i

def left (b : ℕ) (G : ℕ → Finset α) (k : ℕ) := side b G k (· < k)
def right (b : ℕ) (G : ℕ → Finset α) (k : ℕ) := side b G k (k < ·)

theorem share (f : Covers b S G) (l : i < j) (r : j < b) (p : a ∈ G i) (q : a ∈ G j) :
    a ∈ shared b S G :=
  mem_filter.mpr ⟨f j r q,i,l.trans r,p,j,r,q,l⟩

theorem private_cost (f : Covers b S G) :
    mass b (alone (shared b S G) G) + (shared b S G).card ≤ S.card := by
  let T := shared b S G
  have pair : (↑(range b) : Set ℕ).PairwiseDisjoint (alone T G) := by
    intro i hi j hj ne
    apply Finset.disjoint_left.mpr
    intro a u w
    obtain ⟨p,m⟩ := mem_sdiff.mp u
    have q := (mem_sdiff.mp w).1
    rcases ne.lt_or_gt with l|l
    · exact m (share f l (mem_range.mp hj) p q)
    · exact m (share f l (mem_range.mp hi) q p)
  have e : (range b).biUnion (alone T G) ⊆ S \ T := by
    intro a ha
    obtain ⟨i,m,v⟩ := mem_biUnion.mp ha
    obtain ⟨u,w⟩ := mem_sdiff.mp v
    exact mem_sdiff.mpr ⟨f _ (mem_range.mp m) u,w⟩
  have v := card_le_card e
  rw [card_biUnion pair] at v
  exact (Nat.add_le_add_right v T.card).trans_eq (card_sdiff_add_card_eq_card (filter_subset _ _))

theorem shared_cost (g : Marked s b S G) (v : Budget s b A p) :
    mass b (common (shared b S G) G) ≤ A*(shared b S G).card + b*p :=
  v _ _ (fun _ _ => inter_subset_right) (g.mono (filter_subset _ _) fun _ _ => inter_subset_left)

theorem left_sub (f : Covers b S G) (hk : k < b) :
    left b G k ⊆ common (shared b S G) G k := by
  intro a ha
  obtain ⟨p,i,_,l,q⟩ := mem_filter.mp ha
  exact mem_inter.mpr ⟨p,share f l hk q p⟩

theorem right_sub (f : Covers b S G) :
    right b G k ⊆ common (shared b S G) G k := by
  intro a ha
  obtain ⟨p,i,hi,l,q⟩ := mem_filter.mp ha
  exact mem_inter.mpr ⟨p,share f l hi p q⟩

theorem divide (m : a ∈ G k) :
    a ∈ alone (shared b S G) G k ∪ left b G k ∪ right b G k := by
  by_cases e : a ∈ shared b S G
  · obtain ⟨i,hi,p,j,hj,q,l⟩ := (mem_filter.mp e).2
    rcases lt_or_ge i k with x|x
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨m,i,hi,x,p⟩))
    · exact mem_union_right _ (mem_filter.mpr ⟨m,j,hj,x.trans_lt l,q⟩)
  · exact mem_union_left _ (mem_union_left _ (mem_sdiff.mpr ⟨m,e⟩))

theorem left_hit (m : a ∈ left b (merge t F) k) : ∃ i < k*t, a ∈ F i := by
  obtain ⟨_,j,_,hj,u⟩ := mem_filter.mp m
  obtain ⟨i,_,hi,w⟩ := mem_merge.mp u
  exact ⟨i,hi.trans_le (right_end hj t),w⟩

theorem right_hit (m : a ∈ right b (merge t F) k) :
    ∃ i < b*t, k*t+t ≤ i ∧ a ∈ F i := by
  obtain ⟨_,j,hj,h,u⟩ := mem_filter.mp m
  obtain ⟨i,l,hi,w⟩ := mem_merge.mp u
  exact ⟨i,hi.trans_le (right_end hj t),(left_end h t).trans l,w⟩

end
end Voronoi.Columns
