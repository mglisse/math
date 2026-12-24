import Voronoi.Depths.Scales

/-!
# Naming a chain by its descendant records and strict descendant exceptions
-/

namespace Voronoi.Depths

open Finset Branches
open scoped Classical
noncomputable section

variable {γ : Type} [PartialOrder γ]
variable {A R V U : Finset γ} {j : γ → ℤ} {F n k : ℕ} {a b c d v w : γ}
variable {G H L : ℤ} {f g : γ → γ}
variable {E : Finset γ} {u : γ} {δ : Type} [LinearOrder δ] {p : γ → δ}

/-- An exceptional node contributes a second kind of record, visible
at strict ancestors only. At the node itself this tag disappears. -/
def tags (A E : Finset γ) := (A.image (·,false)) ∪ (E.image (·,true))

def name (A E : Finset γ) (v : γ) :=
  (tags A E).filter fun e => v ≤ e.1 ∧ (e.2 = true → v < e.1)

theorem below {a : γ} : (a,false) ∈ name A E v ↔ a ∈ A ∧ v ≤ a := by
  simp [name,tags]

theorem strict {a : γ} : (a,true) ∈ name A E v ↔ a ∈ E ∧ v < a := by
  simp [name,tags,and_iff_right_of_imp (fun x : v < a => x.le)]

theorem nested (A E : Finset γ) (h : v ≤ w) : name A E w ⊆ name A E v := by
  intro e m
  obtain ⟨i,x,f⟩ := mem_filter.mp m
  exact mem_filter.mpr ⟨i,h.trans x,fun a => lt_of_le_of_lt h (f a)⟩

theorem comparable (τ : Tree γ F) (h : ∃ a, a ∈ name A E v ∧ a ∈ name A E w) :
    v ≤ w ∨ w ≤ v := by
  obtain ⟨a,l,r⟩ := h
  exact τ.chain (mem_filter.mp l).2.1 (mem_filter.mp r).2.1

theorem change (e : v < w) (same : name A E v = name A E w) : w ∉ E := by
  intro h
  have a : (w,true) ∈ name A E v := strict.mpr ⟨h,e⟩
  rw [same] at a
  exact (strict.mp a).2.false

theorem laminar {β : Type} [Fintype β] {U : Finset β} {V : Finset (Finset β)}
    (e : U.Nonempty) (s : ∀ S ∈ V, S.Nonempty ∧ S ⊆ U)
    (n : ∀ S ∈ V, ∀ T ∈ V, (∃ x, x ∈ S ∧ x ∈ T) → S ⊆ T ∨ T ⊆ S) :
    V.card ≤ 2*U.card := by
  letI : LinearOrder β := LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  refine (Nat.le_succ _).trans (Endpoint.nested_count e s ?_)
  intro S m T k a
  obtain ⟨x,h⟩ := a
  exact n S m T k ⟨x,mem_inter.mp h⟩

theorem few [Fintype γ] (τ : Tree γ F) (ne : ∀ v ∈ V, (name A E v).Nonempty) :
    (V.image (name A E)).card ≤ 2*(A.card + E.card) := by
  rcases V.eq_empty_or_nonempty with rfl|a
  · simp
  obtain ⟨v,i⟩ := a
  have e : (tags A E).Nonempty := (ne v i).mono (filter_subset _ _)
  have b : (tags A E).card ≤ A.card + E.card :=
    (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)
  refine (laminar e ?_ ?_).trans (Nat.mul_le_mul_left 2 b)
  · intro S m
    obtain ⟨w,k,rfl⟩ := mem_image.mp m
    exact ⟨ne w k,filter_subset _ _⟩
  · intro S m T n h
    obtain ⟨v,_,rfl⟩ := mem_image.mp m
    obtain ⟨w,_,rfl⟩ := mem_image.mp n
    exact (comparable τ h).symm.imp (nested _ _) (nested _ _)

theorem forward (τ : Tree γ F) (o : Traversal p) (e : name A E v = name A E w)
    (a : (name A E v).Nonempty) (h : p v ≤ p w) : v ≤ w := by
  obtain ⟨x,l⟩ := a
  rcases comparable τ (v:=v) (w:=w) (A:=A) (E:=E) ⟨x,l,e.subset l⟩ with z|z
  · exact z
  exact o.between le_rfl h (o.mono z)

/-- Dropping nodes with empty names is essential. -/
theorem between (τ : Tree γ F) (o : Traversal p) (e : name A E v = name A E w)
    (a : (name A E v).Nonempty) (b : (name A E u).Nonempty)
    (l : p v ≤ p u) (r : p u ≤ p w) : name A E u = name A E v := by
  have h := o.between (forward τ o e a (l.trans r)) l r
  have sub := nested A E h
  obtain ⟨x,m⟩ := b
  have t := sub m
  rw [e] at t
  have s := o.between (mem_filter.mp m).2.1 r (o.mono (mem_filter.mp t).2.1)
  exact Subset.antisymm sub (e.subset.trans (nested A E s))

end
end Voronoi.Depths
