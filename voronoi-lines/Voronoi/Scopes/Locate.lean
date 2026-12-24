import Voronoi.Portions.Count

/-!
# The finite forest determined by a nested sequence of partitions
-/

namespace Voronoi.Scopes

open Finset Heavy Portions OrderDual
open scoped Classical
noncomputable section

variable {ι η κ : Type} [Fintype ι] {b : ι → ℕ} {u : ℕ → ι → η}
variable {i j : ι} {m n : ℕ} {A : Finset ι} {s : ι → κ}

def Nested (u : ℕ → ι → η) :=
  ∀ ⦃m n⦄, m ≤ n → ∀ ⦃i j⦄, u m i = u m j → u n i = u n j

def point (u : ℕ → ι → η) (b : ι → ℕ) (i : ι) : ℕᵒᵈ × (Set ι)ᵒᵈ :=
  (toDual (b i),toDual {j | u (b i) j = u (b i) i})

def nodes (u : ℕ → ι → η) (b : ι → ℕ) := univ.image (point u b)

abbrev Node (u : ℕ → ι → η) (b : ι → ℕ) := ↥(nodes u b)

def locate (u : ℕ → ι → η) (b : ι → ℕ) (i : ι) : Node u b :=
  ⟨point u b i, mem_image_of_mem _ (mem_univ _)⟩

theorem size (u : ℕ → ι → η) (b : ι → ℕ) : Fintype.card (Node u b) ≤ Fintype.card ι := by
  rw [Fintype.card_coe,← card_univ]
  exact card_image_le

theorem exists_at (v : Node u b) : ∃ i, locate u b i = v := by
  obtain ⟨i,_,h⟩ := mem_image.mp v.property
  exact ⟨i, Subtype.ext h⟩

theorem Nested.order (a : Nested u) : locate u b i ≤ locate u b j ↔
    b j ≤ b i ∧ u (b i) i = u (b i) j := by
  change b j ≤ b i ∧ {k | u (b j) k = u (b j) j} ⊆ {k | u (b i) k = u (b i) i} ↔ _
  exact ⟨fun ⟨h,g⟩ => ⟨h,(show u (b i) j = u (b i) i from g (by exact rfl)).symm⟩,
    fun ⟨h,g⟩ => ⟨h,fun _ l => (a h l).trans g.symm⟩⟩

theorem Nested.same (a : Nested u) : locate u b i = locate u b j ↔
    b i = b j ∧ u (b i) i = u (b i) j := by
  rw [le_antisymm_iff, a.order, a.order]
  constructor
  · exact fun ⟨⟨h,g⟩,k,_⟩ => ⟨le_antisymm k h,g⟩
  rintro ⟨h,g⟩
  exact ⟨⟨h.ge,g⟩,h.le,by rw [← h,g]⟩

theorem Nested.strict (a : Nested u) : locate u b i < locate u b j ↔
    b j < b i ∧ u (b i) i = u (b i) j := by
  rw [lt_iff_le_and_ne,a.order,ne_eq,a.same]
  grind

theorem Nested.forest (a : Nested u) (b : ι → ℕ) : Forest (Node u b) := by
  intro v w t
  obtain ⟨i,rfl⟩ := exists_at v
  obtain ⟨j,rfl⟩ := exists_at w
  obtain ⟨k,rfl⟩ := exists_at t
  simp only [a.order]
  rintro ⟨_,x⟩ ⟨_,y⟩
  rcases le_total (b i) (b j) with l | l
  · exact Or.inr ⟨l,y.trans (a l x).symm⟩
  · exact Or.inl ⟨l,x.trans (a l y).symm⟩

theorem Nested.chain (a : Nested u) (b : ι → ℕ)
    (h : ∀ i ∈ A, ∀ j ∈ A, s i = s j → ∀ m, u m i = u m j) : Chain A (locate u b) s := by
  intro i hi j hj e
  rcases le_total (b i) (b j) with l | l
  · exact Or.inr (a.order.mpr ⟨l,(h i hi j hj e _).symm⟩)
  · exact Or.inl (a.order.mpr ⟨l,h i hi j hj e _⟩)

end
end Voronoi.Scopes
