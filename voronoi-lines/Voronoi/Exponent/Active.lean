import Voronoi.Exponent.AlternatingModel

/-!
# Restricting the order test to vertices incident with an edge

This allows the geometric argument to use the witnesses of the
tested edges for every label, with no hypothesis on isolated sites.
-/

namespace Voronoi.Exponent.Layers

open Finset

variable {α : Type*} [DecidableEq α] {G : α → α → Prop}
variable {V A B : Finset α} {M : Finset (α × α)} {a b : α} {q : ℕ}

def Active (G : α → α → Prop) (V : Finset α) : Prop :=
  ∀ i ∈ V, ∃ j ∈ V, G i j

omit [DecidableEq α] in
theorem Rooted.incident (r : Rooted G a A) (simple : Simple G)
    (ha : A ⊆ V) (one : ∃ x ∈ A, ∃ y ∈ V, G x y) :
    ∀ x ∈ A, ∃ y ∈ V, G x y := by
  obtain ⟨x,hx,y,hy,xy⟩ := one
  let P (i : α) := ∃ j ∈ V, G i j
  have p : P a := by
    by_contra fail
    have same := r.reach (fun z => z = a) rfl (fun u _ v hv uv e => by
      subst u; exact (fail ⟨v,ha hv,uv⟩).elim) x hx
    exact fail ⟨y,hy,same ▸ xy⟩
  exact r.reach P p (fun u hu _ _ uv _ => ⟨u,ha hu,simple.1 uv⟩)

theorem Branch.incident (b : Branch G M A q) (simple : Simple G) (ha : A ⊆ V)
    (m : Matching G V M) (ne : M.Nonempty) :
    ∀ x ∈ A, ∃ y ∈ V, G x y := by
  obtain ⟨o,r⟩ := b.connected
  obtain ⟨e,he⟩ := ne
  obtain ⟨x,hx,edge⟩ := b.adjacent e he
  refine r.incident simple ha ⟨x,hx,?_⟩
  rcases edge with l|r
  · exact ⟨e.1,(m.mem _ he).1,l⟩
  · exact ⟨e.2,(m.mem _ he).2.1,r⟩

theorem Matching.active (m : Matching G V M) (simple : Simple G) : Active G (used M) := by
  intro i hi
  obtain ⟨e,he,mem⟩ := mem_biUnion.mp hi
  have both := ends_used he
  have g := (m.mem _ he).2.2
  simp only [ends,mem_insert,mem_singleton] at mem
  rcases mem with rfl|rfl
  · exact ⟨e.2,both (by simp [ends]),g⟩
  · exact ⟨e.1,both (by simp [ends]),simple.1 g⟩

theorem active_exclusion (simple : Simple G)
    (orders : ∀ S ⊆ V, S.card ≤ 9*q+6 → Active G S →
      ∃ p : α → ℝ, Set.InjOn p (S : Set α) ∧ NoAlternation G S p) :
    ¬ Model G V q := by
  rintro ⟨S,hS,size,M,m,card,A,sa,B,sb,C,_,disj,_,_,ba,bb,_⟩
  let W := A ∪ B ∪ used M
  have ha : A ⊆ W := subset_union_left.trans subset_union_left
  have hb : B ⊆ W := subset_union_right.trans subset_union_left
  have hu : used M ⊆ W := subset_union_right
  have sub : W ⊆ S := union_subset (union_subset sa sb) m.used_sub
  have mw : Matching G W M := by
    refine ⟨fun e he => ?_,m.disj⟩
    have inc := (ends_used he).trans hu
    exact ⟨inc (by simp [ends]),inc (by simp [ends]),(m.mem _ he).2.2⟩
  have ne : M.Nonempty := card_pos.mp (by omega)
  have active : Active G W := by
    intro x hx
    rcases mem_union.mp hx with first|last
    · rcases mem_union.mp first with left|right
      · exact ba.incident simple ha mw ne x left
      · exact bb.incident simple hb mw ne x right
    · obtain ⟨y,hy,g⟩ := m.active simple _ last
      exact ⟨y,hu hy,g⟩
  obtain ⟨p,inj,order⟩ := orders W (sub.trans hS) ((card_le_card sub).trans size) active
  exact forbidden simple order inj mw card ha hb disj ba bb

end Voronoi.Exponent.Layers
