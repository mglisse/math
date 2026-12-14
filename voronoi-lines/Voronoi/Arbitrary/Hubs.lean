import Voronoi.Arbitrary.Tallies

/-!
# Counting paths from points of the small sphere to label representatives

Each of the two ends of a path is a vertex of a bipartite graph. Its
independent edges are disjoint, so the plane obstruction gives constant
outdegree, regardless of the number of paths meeting at a tie.
-/

namespace Voronoi.Arbitrary

open Exponent Exponent.Nearest Set Filter Finset
open scoped Classical Topology

namespace Hubs

open Plane Layers Sum

variable {α β : Type} {A : Finset α} {B : Finset β} {p : α → β → Prop}

def Adj (p : α → β → Prop) : α ⊕ β → α ⊕ β → Prop
  | inl a, inr b => p a b
  | inr b, inl a => p a b
  | _, _ => False

theorem simple : Simple (Adj p) := by
  constructor
  · intro a b
    cases a <;> cases b <;> exact id
  · intro a
    cases a <;> exact id

theorem drawn (X : α → ℂ) (Y : β → ℂ) (D : α → β → Set ℂ)
    (path : ∀ a ∈ A, ∀ b ∈ B, p a b → JoinedIn (D a b) (X a) (Y b))
    (split : ∀ a ∈ A, ∀ b ∈ B, p a b → ∀ c ∈ A, ∀ d ∈ B, p c d →
      a ≠ c → b ≠ d → Disjoint (D a b) (D c d))
    (V : Finset (α ⊕ β)) (h : V ⊆ A.disjSum B) :
    Nonempty (GraphImage (Adj p) V ℂ) := by
  let arc : α ⊕ β → α ⊕ β → Set ℂ
    | inl a, inr b => D a b
    | inr b, inl a => D a b
    | _, _ => ∅
  refine ⟨Sum.elim X Y,arc,?_,?_⟩
  · rintro (a|a) ha (b|b) hb e
    · exact False.elim e
    · exact path a (inl_mem_disjSum.mp (h ha)) b (inr_mem_disjSum.mp (h hb)) e
    · exact (path b (inl_mem_disjSum.mp (h hb)) a (inr_mem_disjSum.mp (h ha)) e).symm
    · exact False.elim e
  · rintro (a|a) ha (b|b) hb g (c|c) hc (d|d) hd f u v w z <;>
      first | exact False.elim g | exact False.elim f | skip
    all_goals
      replace ha := h ha
      replace hb := h hb
      replace hc := h hc
      replace hd := h hd
      simp only [inl_mem_disjSum,inr_mem_disjSum,ne_eq,inl.injEq,inr.injEq,Adj,arc] at *
      apply split <;> assumption

theorem count [∀ a, DecidablePred (p a)] (X : α → ℂ) (Y : β → ℂ) (D : α → β → Set ℂ)
    (path : ∀ a ∈ A, ∀ b ∈ B, p a b → JoinedIn (D a b) (X a) (Y b))
    (split : ∀ a ∈ A, ∀ b ∈ B, p a b → ∀ c ∈ A, ∀ d ∈ B, p c d →
      a ≠ c → b ≠ d → Disjoint (D a b) (D c d)) :
    ∑ a ∈ A, (B.filter (p a)).card ≤ 16384 * (A.card + B.card) := by
  let V := A.disjSum B
  have ex : ¬ Model (Adj p) V V.card :=
    GraphImage.excluded simple (fun W h _ => drawn X Y D path split W h)
  obtain ⟨out,s,w⟩ := Layers.orient simple Nat.lt_two_pow_self.le (by decide : 1 ≤ 2) ex
  obtain ⟨r,hr⟩ : ∃ r : α → β → Prop, ∀ a b, r a b ↔ inl a ∈ out (inr b) :=
    ⟨fun a b => inl a ∈ out (inr b),fun _ _ => Iff.rfl⟩
  have size (a) (ha : a ∈ A) :
      (B.filter (p a)).card ≤ 16384 + (B.filter (r a)).card := by
    have g : B.filter (p a) ⊆ (B.filter fun b => inr b ∈ out (inl a)) ∪ B.filter (r a) := by
      intro b hb
      obtain ⟨m,e⟩ := mem_filter.mp hb
      rcases w _ (inl_mem_disjSum.mpr ha) _ (inr_mem_disjSum.mpr m) e with u|u
      · exact mem_union_left _ (mem_filter.mpr ⟨m,u⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨m,(hr _ _).mpr u⟩)
    refine (card_le_card g).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_right ?_ _))
    exact (card_le_card_of_injOn inr (fun b hb => (mem_filter.mp hb).2)
      Sum.inr_injective.injOn).trans (s _).1
  have back (b) (_ : b ∈ B) : (A.filter fun a => r a b).card ≤ 16384 :=
    (card_le_card_of_injOn inl (fun a ha => (hr _ _).mp (mem_filter.mp ha).2)
      Sum.inl_injective.injOn).trans (s _).1
  refine (Finset.sum_le_sum size).trans ?_
  rw [sum_add_distrib,transpose A B r]
  simpa only [sum_const,smul_eq_mul] using
    (Nat.add_le_add_left (sum_flat back) (A.card * 16384)).trans_eq (by ring :
      A.card * 16384 + B.card * 16384 = 16384 * (A.card + B.card))

end Hubs

end Voronoi.Arbitrary
