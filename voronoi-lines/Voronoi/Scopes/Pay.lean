import Voronoi.Scopes.Locate

/-!
# Bounding the number of nodes used by one record
-/

namespace Voronoi.Scopes

open Finset Heavy Portions OrderDual
open scoped Classical
noncomputable section

variable {ι η κ : Type} [Fintype ι] {b : ι → ℕ} {u : ℕ → ι → η}
variable {i j : ι} {m n : ℕ} {A : Finset ι} {s : ι → κ}

omit [Fintype ι] in
theorem refine_count {β δ : Type} [DecidableEq β] [DecidableEq δ] {f : ι → β} {g : ι → δ}
    (price : ∀ t, ((A.filter (fun i => f i = t)).image g).card ≤ n)
    (base : (A.image f).card ≤ m) : (A.image g).card ≤ m*n := by
  let W := fun t => (A.filter (fun i => f i = t)).image g
  have sub : A.image g ⊆ (A.image f).biUnion W := by
    intro w h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    exact mem_biUnion.mpr ⟨_,mem_image_of_mem f hi,mem_image_of_mem g (mem_filter.mpr ⟨hi,rfl⟩)⟩
  have a := sum_le_sum (s:=A.image f) fun t _ => price t
  rw [sum_const,smul_eq_mul] at a
  exact (card_le_card sub).trans (card_biUnion_le.trans
    (a.trans (Nat.mul_le_mul_right _ base)))

omit [Fintype ι] in
theorem transfer {β δ : Type} [DecidableEq β] [DecidableEq δ] {f : ι → β} {g : ι → δ}
    (go : ∀ i ∈ A, ∀ j ∈ A, f i = f j → g i = g j) :
    (A.image g).card ≤ (A.image f).card := by
  by_cases h : Nonempty ι
  case neg => simp [Finset.eq_empty_of_forall_notMem (s:=A) fun i _ => h ⟨i⟩]
  choose! p w using fun t (ht : t ∈ A.image f) => mem_image.mp ht
  refine le_trans (card_le_card (t:=(A.image f).image (g ∘ p)) ?_) card_image_le
  intro t ht
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
  have a := mem_image_of_mem f hi
  exact mem_image.mpr ⟨_,a,go _ (w _ a).1 _ hi (w _ a).2⟩

omit [Fintype ι] in
theorem places_image {γ : Type} [DecidableEq γ] (A : Finset ι) (f : ι → γ)
    (s : ι → κ) (k : κ) : places A f s k = (A.filter fun i => s i = k).image f := by
  unfold places
  congr!

theorem Nested.few [DecidableEq η] (a : Nested u)
    (base : Few A b s m)
    (cost : ∀ k t, (((A.filter fun i => s i = k).filter
        fun i => b i = t).image (u t)).card ≤ n) :
    Few A (locate u b) s (m*n) := by
  intro k
  have h := base k
  rw [places_image] at h ⊢
  refine refine_count ?_ h
  intro t
  refine (transfer (f:=u t) ?_).trans (cost k t)
  intro i hi j hj e
  have l := (mem_filter.mp hi).2
  have r := (mem_filter.mp hj).2
  exact a.same.mpr ⟨l.trans r.symm,by rw [l]; exact e⟩

end
end Voronoi.Scopes
