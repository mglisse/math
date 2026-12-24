import Voronoi.Depths.Names
import Voronoi.Branches.Lowest

/-!
# A change of the descendant records in a short chain of comparisons
-/

namespace Voronoi.Loans

open Finset Branches Depths
open scoped Classical
noncomputable section

variable {γ : Type} [PartialOrder γ] [Fintype γ]
variable {A V U : Finset γ} {j : γ → ℤ} {F n : ℕ} {a b c d r f g : γ → γ}
variable {v w x y u : γ} {G : ℤ}

/-- The node v is a time. Its record r v lies below the smaller cells
a v and b v. A return on the same pair in both smaller cells must
make the cell b w of the larger time extend above the smaller time. -/
structure Jump (V : Finset γ) (r a b : γ → γ) : Prop where
  low : ∀ v ∈ V, a v ≤ r v
  mid : ∀ v ∈ V, b v ≤ a v
  high : ∀ v ∈ V, v ≤ b v
  step : ∀ v ∈ V, ∀ w ∈ V, w < v → a w ≤ r v → a v ≤ r w → b w ≤ v

omit [Fintype γ] in
theorem Jump.full (p : Jump V r a b) (h : v ∈ V) : v ≤ r v :=
  (p.high v h).trans ((p.mid v h).trans (p.low v h))

omit [Fintype γ] in
theorem shrink (A : Finset γ) (h : v ≤ w) :
    trace A w ⊆ trace A v := fun _ m =>
  mem_filter.mpr ⟨(mem_filter.mp m).1,h.trans (mem_filter.mp m).2⟩

omit [Fintype γ] in
theorem Jump.strict (p : Jump V r a b) (s : ∀ v ∈ V, r v ∈ A)
    (i : v ∈ V) (k : w ∈ V) (ord : w < v)
    (eq : trace A (a v) = trace A (a w))
    (flat : trace A (a w) = trace A (b w)) :
    trace A (a v) = trace A v := by
  have l := (mem_filter.mp (eq.subset
    (show r v ∈ trace A (a v) from mem_filter.mpr ⟨s v i,p.low v i⟩))).2
  have t := (mem_filter.mp (eq.symm.subset
    (show r w ∈ trace A (a w) from mem_filter.mpr ⟨s w k,p.low w k⟩))).2
  refine Subset.antisymm (shrink A ((p.high v i).trans (p.mid v i))) ?_
  rw [eq,flat]
  exact shrink A (p.step v i w k ord l t)

/-- If two consecutive readings give the same answer, each answer
occurs at most once among the exceptional times. -/
theorem Jump.count (τ : Tree γ F) (p : Jump V r a b) (s : ∀ v ∈ V, r v ∈ A)
    (ex : ∀ v ∈ V, trace A (a v) ≠ trace A v) :
    (V.filter fun v => trace A (a v) = trace A (b v)).card ≤ 2*A.card := by
  let W := V.filter fun v => trace A (a v) = trace A (b v)
  let t := fun v => trace A (a v)
  have ne : ∀ v ∈ V, r v ∈ t v := fun v i => mem_filter.mpr ⟨s v i,p.low v i⟩
  have inj : Set.InjOn t (↑W : Set γ) := by
    intro v i w k eq
    obtain ⟨m,l⟩ := mem_filter.mp i
    obtain ⟨z,h⟩ := mem_filter.mp k
    have bw := (mem_filter.mp (eq.subset (ne v m))).2
    have same := (p.high w z).trans ((p.mid w z).trans bw)
    rcases (τ.chain (p.full m) same) with q|q
    · exact q.eq_or_lt.resolve_right fun h' => ex w z (p.strict s z m h' eq.symm l)
    · exact (q.eq_or_lt.resolve_right fun h' => ex v m (p.strict s m z h' eq h)).symm
  change W.card ≤ _
  rcases W.eq_empty_or_nonempty with h|h
  · simp [h]
  rw [← card_image_iff.mpr inj]
  refine Depths.laminar ?_ ?_ ?_
  · obtain ⟨v,i⟩ := h
    exact ⟨r v,s v (mem_filter.mp i).1⟩
  · intro S m
    obtain ⟨v,i,rfl⟩ := mem_image.mp m
    exact ⟨⟨r v,ne v (mem_filter.mp i).1⟩,filter_subset _ _⟩
  · intro S m T k e
    obtain ⟨v,_,rfl⟩ := mem_image.mp m
    obtain ⟨w,_,rfl⟩ := mem_image.mp k
    obtain ⟨y,h⟩ := e
    exact Branches.nested τ A ⟨y,mem_inter.mpr h⟩

end
end Voronoi.Loans
