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
variable {φ : α → ι → ι}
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

/-- The order on the occurrence names can be different at each label. -/
def LocalCharge (φ : α → ι → ι) (A : α × α → Finset ι) (P : α → Finset ι) : Prop :=
  ∀ e : α × α, Separated ((A e).image (φ e.1)) (P e.1) ∧
    Separated ((A e).image (φ e.2)) (P e.2)

theorem maximal (f g : ι → ι) (U S T : Finset ι) :
    ∃ V ⊆ U, Separated (V.image f) S ∧ Separated (V.image g) T ∧
      ∀ t ∈ U, ∃ i ∈ V, f t ∈ window S (f i) ∨ g t ∈ window T (g i) := by
  let G := U.powerset.filter fun V =>
    Separated (V.image f) S ∧ Separated (V.image g) T
  have emp (R : Finset ι) : Separated ∅ R := by simp [Separated]
  obtain ⟨V,hV,m⟩ := exists_max_image G card
    ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp [emp]⟩⟩
  obtain ⟨sub,x,y⟩ := mem_filter.mp hV
  have a := mem_powerset.mp sub
  refine ⟨V,a,x,y,fun t ht => ?_⟩
  by_contra! h
  have u := extend x (t:=f t) fun i hi => by
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact (h j hj).1
  have v := extend y (t:=g t) fun i hi => by
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact (h j hj).2
  have bound := m (insert t V)
    (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset ht a),by
      rw [image_insert,image_insert]
      exact ⟨u,v⟩⟩)
  have no : t ∉ V := fun b => (h t b).1 (center _ _)
  rw [card_insert_of_notMem no] at bound
  omega

/-- Each selected occurrence starts up to two intervals, one from
each endpoint. All the demands must be covered in some direction. -/
def Covers (φ : α → ι → ι) (B A : α × α → Finset ι) (P : α → Finset ι) : Prop :=
  ∀ e, ∀ t ∈ B e, ∃ i ∈ A e, φ e.1 t ∈ window (P e.1) (φ e.1 i) ∨
    φ e.2 t ∈ window (P e.2) (φ e.2 i)

omit [Fintype α] in
theorem select (φ : α → ι → ι) (B : α × α → Finset ι) (P : α → Finset ι) :
    ∃ A, (∀ e, A e ⊆ B e) ∧ LocalCharge φ A P ∧ Covers φ B A P := by
  choose A a b c d using fun e : α × α => maximal (φ e.1) (φ e.2) (B e) (P e.1) (P e.2)
  exact ⟨A,a,fun e => ⟨b e,c e⟩,d⟩

end
end Voronoi.Rounding
