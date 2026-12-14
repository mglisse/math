import Voronoi.Exponent.MinorCore
import Voronoi.Exponent.PairOrder
import Voronoi.Exponent.Separated

/-!
# Witness-order tests and the minor model of the global count
-/

namespace Voronoi.Exponent.Layers

open Finset
open scoped Classical

variable {α : Type*} [DecidableEq α] {G : α → α → Prop}
variable {V : Finset α} {a b : α} {q : ℕ} {left : α → Prop}

/-- True on one side of the partition. -/
def Bipartite (G : α → α → Prop) (left : α → Prop) : Prop :=
  ∀ ⦃i j⦄, G i j → (left i ↔ ¬ left j)

noncomputable def pairs (G : α → α → Prop) (left : α → Prop) (V : Finset α) :=
  (V ×ˢ V).filter fun z => G z.1 z.2 ∧ left z.1

omit [DecidableEq α] in
theorem mem_pairs {e : α × α} :
    e ∈ pairs G left V ↔ (e.1 ∈ V ∧ e.2 ∈ V) ∧ G e.1 e.2 ∧ left e.1 := by
  simp [pairs]

omit [DecidableEq α] in
theorem Core.fresh_neighbor (c : Core G V 1) (ha : a ∈ V) (b : α) :
    ∃ x ∈ V, G a x ∧ x ≠ b := by
  have large := c.deg a ha
  by_contra! h
  have sub : V.filter (G a) ⊆ {b} := by
    intro x hx
    obtain ⟨hy,e⟩ := mem_filter.mp hx
    exact mem_singleton.mpr (h x hy e)
  exact large.not_ge ((card_le_card sub).trans_eq (card_singleton _))

omit [DecidableEq α] in
theorem Core.has_pair (c : Core G V 1) (simple : Simple G) (sides : Bipartite G left) :
    (pairs G left V).Nonempty := by
  obtain ⟨i,hi⟩ := c.ne
  obtain ⟨j,hj,g,_⟩ := c.fresh_neighbor hi i
  by_cases h : left i
  · exact ⟨(i,j),mem_pairs.mpr ⟨⟨hi,hj⟩,g,h⟩⟩
  · exact ⟨(j,i),mem_pairs.mpr ⟨⟨hj,hi⟩,simple.1 g,(sides (simple.1 g)).mpr h⟩⟩

def HasLeaf (W : Finset (α × α)) : Prop :=
  ∃ z ∈ W, (∀ x ∈ W, x.1 = z.1 → x = z) ∨ (∀ x ∈ W, x.2 = z.2 → x = z)

omit [DecidableEq α] in
theorem Core.no_leaf (c : Core G V 1) (simple : Simple G) (sides : Bipartite G left) :
    ¬ HasLeaf (pairs G left V) := by
  rintro ⟨z,hz,h⟩
  obtain ⟨⟨i,j⟩,g,li⟩ := mem_pairs.mp hz
  rcases h with l|r
  · obtain ⟨k,hk,ik,ne⟩ := c.fresh_neighbor i z.2
    have mem : (z.1,k) ∈ pairs G left V := mem_pairs.mpr ⟨⟨i,hk⟩,ik,li⟩
    exact ne (congrArg Prod.snd (l _ mem rfl))
  · obtain ⟨k,hk,jk,ne⟩ := c.fresh_neighbor j z.1
    have a := (sides (simple.1 jk)).mpr ((sides g).mp li)
    have mem : (k,z.2) ∈ pairs G left V := mem_pairs.mpr ⟨⟨hk,j⟩,simple.1 jk,a⟩
    exact ne (congrArg Prod.fst (r _ mem rfl))

theorem leaf_exclusion (simple : Simple G) (sides : Bipartite G left)
    (test : ∀ W ⊆ V, W.card ≤ 9*q+6 → Core G W 1 → (pairs G left W).Nonempty →
      HasLeaf (pairs G left W)) :
    ¬ Model G V q := by
  intro m
  obtain ⟨W,sub,size,c⟩ := m.core simple
  exact c.no_leaf simple sides (test W sub size c (c.has_pair simple sides))

omit [DecidableEq α] in
theorem order_leaf {W : Finset (α × α)} {t : α × α → ℝ} (ne : W.Nonempty)
    (l : ∀ i j, i ≠ j → Height.Split W t Prod.fst i j)
    (r : ∀ i j, i ≠ j → Height.Split W t Prod.snd i j) :
    HasLeaf W :=
  Comparisons.leaf ne (fun _ _ _ _ a b => Prod.ext a b)
    (Height.consecutive l) (Height.consecutive r)

/-- Pairwise comparisons need be supplied only on each of the
two actual sets of incident labels. -/
theorem witness_order_exclusion (simple : Simple G) (sides : Bipartite G left)
    (test : ∀ W ⊆ V, W.card ≤ 9*q+6 → Core G W 1 →
      ∃ t : α × α → ℝ,
      (∀ i ∈ W, left i → ∀ j ∈ W, left j → i ≠ j →
        Height.Split (pairs G left W) t Prod.fst i j) ∧
      (∀ i ∈ W, ¬ left i → ∀ j ∈ W, ¬ left j → i ≠ j →
        Height.Split (pairs G left W) t Prod.snd i j)) :
    ¬ Model G V q := by
  apply leaf_exclusion simple sides
  intro W sub size c ne
  obtain ⟨t,l,r⟩ := test W sub size c
  apply order_leaf (t:=t) ne
  · intro i j ij
    by_cases h : (i ∈ W ∧ left i) ∧ (j ∈ W ∧ left j)
    · exact l _ h.1.1 h.1.2 _ h.2.1 h.2.2 ij
    left
    intro x hx e y hy d
    obtain ⟨⟨a,_⟩,_,b⟩ := mem_pairs.mp hx
    obtain ⟨⟨u,_⟩,_,v⟩ := mem_pairs.mp hy
    exact (h ⟨e ▸ ⟨a,b⟩,d ▸ ⟨u,v⟩⟩).elim
  · intro i j ij
    by_cases h : (i ∈ W ∧ ¬ left i) ∧ (j ∈ W ∧ ¬ left j)
    · exact r _ h.1.1 h.1.2 _ h.2.1 h.2.2 ij
    left
    intro x hx e y hy d
    obtain ⟨⟨_,a⟩,g,b⟩ := mem_pairs.mp hx
    obtain ⟨⟨_,u⟩,k,v⟩ := mem_pairs.mp hy
    exact (h ⟨e ▸ ⟨a,(sides g).mp b⟩,d ▸ ⟨u,(sides k).mp v⟩⟩).elim

end Voronoi.Exponent.Layers
