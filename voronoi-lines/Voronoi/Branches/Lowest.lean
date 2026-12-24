import Voronoi.Branches.Tree

/-!
# All lowest common ancestors of a set of nodes cost only a linear factor
-/

namespace Voronoi.Branches

open Finset Exponent Exponent.Count Rounding
open scoped Classical
noncomputable section

variable {α ι β γ δ : Type} [Fintype α] [LinearOrder α] [Fintype ι]
variable [Fintype γ] [PartialOrder γ] [LinearOrder δ]
variable {p q : ι → γ} {g : ι → Finset α} {i j t u : ι}
variable {S T : Finset α} {x y : α} {e : α × α} {U V : Finset ι}
variable {a b c d r s : γ} {w v : γ → δ} {A B : Finset γ}
variable {C D F G K L M n m h k : ℕ}

/-- The selected nodes below a given one. -/
def trace (A : Finset γ) (c : γ) := A.filter (c ≤ ·)

def forks (A : Finset γ) :=
  univ.filter fun d => ∃ a ∈ A, ∃ b ∈ A, Lowest d a b

theorem forks_le (m : d ∈ forks A) (s : trace A d ⊆ trace A c) : c ≤ d := by
  obtain ⟨a,ma,b,mb,l⟩ := (mem_filter.mp m).2
  exact l.2.2 _ (mem_filter.mp (s (mem_filter.mpr ⟨ma,l.1⟩))).2
    (mem_filter.mp (s (mem_filter.mpr ⟨mb,l.2.1⟩))).2

omit [Fintype γ] in
theorem nested (τ : Tree γ F) (A : Finset γ) (h : (trace A c ∩ trace A d).Nonempty) :
    trace A c ⊆ trace A d ∨ trace A d ⊆ trace A c := by
  obtain ⟨a,m⟩ := h
  obtain ⟨l,r⟩ := mem_inter.mp m
  rcases τ.chain (mem_filter.mp l).2 (mem_filter.mp r).2 with x|x
  · exact .inr (fun _ p => mem_filter.mpr ⟨(mem_filter.mp p).1,x.trans (mem_filter.mp p).2⟩)
  exact .inl (fun _ p => mem_filter.mpr ⟨(mem_filter.mp p).1,x.trans (mem_filter.mp p).2⟩)

private theorem flat_bound {α : Type} [Fintype α] {U : Finset α} {V : Finset (Finset α)}
    (nonempty : U.Nonempty) (sub : ∀ s ∈ V, s.Nonempty ∧ s ⊆ U)
    (nest : ∀ s ∈ V, ∀ t ∈ V, (∃ a, a ∈ s ∧ a ∈ t) → s ⊆ t ∨ t ⊆ s) :
    V.card ≤ 2*U.card := by
  letI : LinearOrder α := LinearOrder.lift' (Fintype.equivFin α) (Fintype.equivFin α).injective
  exact Nat.le_of_succ_le (Endpoint.nested_count nonempty sub fun s u t v e => by
    obtain ⟨x,m⟩ := e
    exact nest s u t v ⟨x,mem_inter.mp m⟩)

/-- The trace distinguishes every fork. These traces form a nested family. -/
theorem forks_size (τ : Tree γ F) (A : Finset γ) : (forks A).card ≤ 2*A.card := by
  rcases A.eq_empty_or_nonempty with rfl|ne
  · simp [forks]
  have inj : Set.InjOn (trace A) (↑(forks A) : Set γ) := by
    intro c u d v h
    exact le_antisymm (forks_le v h.symm.subset) (forks_le u h.subset)
  rw [← card_image_iff.mpr inj]
  refine flat_bound ne ?_ ?_
  · intro S m
    obtain ⟨c,h,rfl⟩ := mem_image.mp m
    obtain ⟨a,ma,b,_,l⟩ := (mem_filter.mp h).2
    exact ⟨⟨a,mem_filter.mpr ⟨ma,l.1⟩⟩,filter_subset _ _⟩
  intro S u T v h
  obtain ⟨c,_,rfl⟩ := mem_image.mp u
  obtain ⟨d,_,rfl⟩ := mem_image.mp v
  obtain ⟨x,m⟩ := h
  exact nested τ _ ⟨x,mem_inter.mpr m⟩

end
end Voronoi.Branches
