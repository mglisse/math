import Voronoi.Tickets.Stage
import Voronoi.Branches.Junction

/-!
# Testing one point per disjoint interval of a pair
-/

namespace Voronoi.Lanes

open Finset Timeline Tickets Branches
open scoped Classical
noncomputable section

variable {α β γ δ ι κ τ ν : Type}
variable {I J : Finset ι} {i j u v : ι}
variable {p q : ι → γ} {e : ι → α × α} {k : ι → κ}
variable {x y : ι → τ} {w w' : γ → τ}
variable {b n D K L h m F : ℕ}

variable [LinearOrder τ]

/-- On each pair select intervals greedily, keeping their actual
right endpoints and the name at the selected mark. -/
theorem pick (e : ι → α × α) (low : ∀ i ∈ I, x i ≤ y i) :
    ∃ J ⊆ I,
      (∀ i ∈ J, ∀ j ∈ J, e i = e j → y i < y j → y i < x j) ∧
      ∀ i ∈ I, ∃ j ∈ J, e j = e i ∧ x i ≤ y j ∧ y j ≤ y i := by
  induction I using Finset.strongInductionOn with
  | _ I ih =>
    rcases I.eq_empty_or_nonempty with rfl|n
    · exact ⟨∅,Subset.rfl,by simp,by simp⟩
    obtain ⟨a,m,first⟩ := exists_min_image I y n
    let W := I.filter fun i => e a ≠ e i ∨ y a < x i
    have sub : W ⊆ I := filter_subset _ _
    have lt : W ⊂ I := (ssubset_iff_of_subset sub).mpr
      ⟨a,m,fun u => (low a m).not_gt ((mem_filter.mp u).2.resolve_left (not_not.mpr rfl))⟩
    obtain ⟨J,t,z,w⟩ := ih W lt fun i u => low _ (sub u)
    have s := insert_subset m (t.trans sub)
    refine ⟨insert a J,s,?_,?_⟩
    · intro i u j v eq d
      rcases mem_insert.mp v with rfl|q
      · exact (d.not_ge (first i (s u))).elim
      rcases mem_insert.mp u with rfl|r
      · exact (mem_filter.mp (t q)).2.resolve_left (not_not.mpr eq)
      exact z i r j q eq d
    intro i u
    by_cases b : e a ≠ e i ∨ y a < x i
    · obtain ⟨j,l,q⟩ := w _ (mem_filter.mpr ⟨u,b⟩)
      exact ⟨j,mem_insert_of_mem l,q⟩
    push Not at b
    exact ⟨a,mem_insert_self _ _,b.1,b.2,first _ u⟩

variable [Fintype α]

/-- At each step the bottom nodes are ordered globally. The longer
gaps up to the tops are only required on the same edge. -/
def Test (I : Finset ι) (x y : ι → τ) (e : ι → α × α) (k : ι → κ) (b D : ℕ) :=
  ∀ (E : Finset (α × α)) (r : Fin b → E → ι),
    (∀ j a, r j a ∈ I) → (∀ j (a : E), e (r j a) = a.val) →
    (∀ j j' a, k (r j a) = k (r j' a)) →
    (∀ j j', j < j' → ∀ a a', y (r j a) < y (r j' a')) →
    (∀ j j', j < j' → ∀ a, y (r j a) < x (r j' a)) → Cheap E D

theorem Test.sub (test : Test I x y e k b D) (s : J ⊆ I) : Test J x y e k b D :=
  fun E r l => test E r fun j a => s (l j a)

theorem Test.picked (test : Test I x y e k b D) (s : J ⊆ I)
    (apart : ∀ i ∈ J, ∀ j ∈ J, e i = e j → y i < y j → y i < x j) :
    Recurs J y e k b D :=
  fun E r l u key gap => test E r (fun j a => s (l j a)) u key gap
    (fun i j t a => apart _ (l i a) _ (l j a) ((u i a).trans (u j a).symm) (gap i j t a a))

end
end Voronoi.Lanes
