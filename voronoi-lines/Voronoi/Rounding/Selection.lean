import Voronoi.Rounding.Windows

/-!
# Selecting a maximal set of actual occurrences
-/

namespace Voronoi.Rounding

open Finset Timeline
open scoped Classical
noncomputable section

variable {α ι : Type} [Fintype α] [Fintype ι] [LinearOrder ι]
variable {A B : α × α → Finset ι} {P : α → Finset ι}
variable {p : ι → ℝ} {w : α → ι → ℝ} {a b k n C D K : ℕ}

variable {S T U V : Finset ι} {t : ι}

theorem extend (a : Separated V S) (outside : ∀ i ∈ V, t ∉ window S i) :
    Separated (insert t V) S := by
  intro i hi j hj lt
  by_contra x
  have none : ∀ k ∈ S, i ≤ k → k ≤ j → False := fun k h u v => x ⟨k,h,u,v⟩
  rcases mem_insert.mp hi with rfl|a'
  · rcases mem_insert.mp hj with rfl|b'
    · exact lt_irrefl _ lt
    · exact outside j b' (mem_window.mpr (.inr (by
        rw [min_eq_right lt.le,max_eq_left lt.le]
        exact none)))
  · rcases mem_insert.mp hj with rfl|b'
    · exact outside i a' (mem_window.mpr (.inr (by
        rw [min_eq_left lt.le,max_eq_right lt.le]
        exact none)))
    · exact x (a i a' j b' lt)

theorem maximal (U S T : Finset ι) :
    ∃ V ⊆ U, Separated V S ∧ Separated V T ∧
      ∀ t ∈ U, ∃ i ∈ V, t ∈ window S i ∨ t ∈ window T i := by
  let G := U.powerset.filter fun V => Separated V S ∧ Separated V T
  have emp (R : Finset ι) : Separated ∅ R := by simp [Separated]
  obtain ⟨V,hV,m⟩ := exists_max_image G card
    ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),emp _,emp _⟩⟩
  obtain ⟨sub,x,y⟩ := mem_filter.mp hV
  have a := mem_powerset.mp sub
  refine ⟨V,a,x,y,fun t ht => ?_⟩
  by_contra! h
  have u := extend x (t:=t) fun i hi => (h i hi).1
  have v := extend y (t:=t) fun i hi => (h i hi).2
  have bound := m (insert t V)
    (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset ht a),u,v⟩)
  have no : t ∉ V := fun b => (h t b).1 (center _ _)
  rw [card_insert_of_notMem no] at bound
  omega

/-- Each selected occurrence starts up to two intervals, one from
each endpoint. All the demands must be covered in some direction. -/
def Covers (B A : α × α → Finset ι) (P : α → Finset ι) : Prop :=
  ∀ e, ∀ t ∈ B e, ∃ i ∈ A e, t ∈ window (P e.1) i ∨ t ∈ window (P e.2) i

theorem select (B : α × α → Finset ι) (P : α → Finset ι) :
    ∃ A, (∀ e, A e ⊆ B e) ∧ Charged univ A P ∧ Covers B A P := by
  choose A a b c d using fun e : α × α => maximal (B e) (P e.1) (P e.2)
  exact ⟨A,a,fun e _ => ⟨b e,c e⟩,d⟩

end
end Voronoi.Rounding
