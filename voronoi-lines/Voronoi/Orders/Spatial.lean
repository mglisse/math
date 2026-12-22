import Voronoi.Orders.Density
import Voronoi.Orders.Space.Choose

/-!
# The repeated-interval condition from the spatial tests
-/

namespace Voronoi.Orders

open Finset Timeline Exponent.Count
open scoped Classical
noncomputable section

variable {α β γ ι κ : Type} [Fintype α] [LinearOrder α] [Fintype ι] [LinearOrder ι]
variable [LinearOrder κ] {M N : Finset (Finset α)} {A B : α × α → Finset ι}
variable {P : α → Finset ι} {E : Finset (α × α)} {T : Finset ι}
variable {r g : Finset α → ℕ} {φ : Finset α → ι} {z : Finset α → κ}
variable {b c X Y Z D m n k a : ℕ}

open Voronoi.Exponent

variable {q L : ℕ} {F : Type} [MetricSpace F] {w : Finset α → F} {K : ℝ}

omit [Fintype α] in
/-- Choose the order before specifying how the graph is counted. -/
theorem traversal (M : Finset (Finset α)) (w : Finset α → F) (b : ℕ)
    (p : 0 < K) (pack : Spatial.Packing F (8*K+2) D) :
    ∃ r : F → ℕ, Set.InjOn r (↑(M.image w) : Set F) ∧
      ∀ E : Finset (α × α), Many E (contract (r ∘ w) (occurrences M)) (Space.need D b) →
        E.Nonempty → ∃ j ∈ M, ∃ a : Annuli b K,
          ∀ e ∈ E, a.record (occurrences M) w j e.1 e.2 := by
  obtain ⟨r,d,h⟩ := Space.ordered (M.image w) p pack b
  refine ⟨r,d,?_⟩
  rintro E ⟨x,m,g⟩ ⟨e,he⟩
  choose i mi xi using fun t e => mem_image.mp (m t e)
  let V (t) := univ.image fun e => w (i t e)
  have inside (t) (e : E) : i t e ∈ M := (mem_occurrences.mp (mi t e)).1
  have v : Space.Intervals (M.image w) r univ V := by
    refine ⟨fun t _ => ⟨_,mem_image_of_mem (fun e => w (i t e)) (mem_univ ⟨e,he⟩)⟩,
      fun t _ => image_subset_iff.mpr (fun e _ => mem_image_of_mem _ (inside _ _)),?_⟩
    intro t _ u _ lt y hy z hz
    obtain ⟨a,_,rfl⟩ := mem_image.mp hy
    obtain ⟨c,_,rfl⟩ := mem_image.mp hz
    exact (xi t a).trans_lt ((g _ _ lt a c).trans_eq (xi _ _).symm)
  obtain ⟨y,my,a,_,_,⟨t,_,core⟩,steps⟩ := h V v
  obtain ⟨u,mu,e⟩ := mem_biUnion.mp my
  obtain ⟨j,hj,rfl⟩ := mem_image.mp (v.inside u mu e)
  refine ⟨j,hj,a,?_⟩
  intro f hf
  let l : E := ⟨f,hf⟩
  have mem (q) : w (i q l) ∈ V q := mem_image_of_mem _ (mem_univ _)
  refine ⟨⟨i t l,mi _ _,core _ (mem t)⟩,?_⟩
  intro t
  obtain ⟨q,_,s⟩ := steps t
  exact ⟨i q l,mi _ _,s _ (mem q)⟩

theorem spatial_priced
    (p : 0 < K) (pack : Spatial.Packing F (8*K+2) D)
    (test : ∀ i ∈ M, ∀ a : Annuli b K, ∀ E : Finset (α × α),
      (∀ e ∈ E, a.record (occurrences M) w i e.1 e.2) → Cheap E L) :
    ∃ r : F → ℕ, Set.InjOn r (↑(M.image w) : Set F) ∧
      Limit univ (contract (r ∘ w) (occurrences M)) (Space.need D b) L := by
  obtain ⟨r,d,h⟩ := traversal M w b p pack
  refine ⟨r,d,?_⟩
  intro E _ m
  rcases E.eq_empty_or_nonempty with rfl|ne
  · intro l; simp
  obtain ⟨j,hj,a,c⟩ := h E m ne
  exact test j hj a E c

theorem spatial (size : (univ : Finset α).card ≤ 2^q)
    (p : 0 < K) (pack : Spatial.Packing F (8*K+2) D)
    (test : ∀ i ∈ M, ∀ a : Annuli b K, Sparse univ (a.record (occurrences M) w i) q L) :
    ∃ r : F → ℕ, Set.InjOn r (↑(M.image w) : Set F) ∧
      Limit univ (contract (r ∘ w) (occurrences M)) (Space.need D b) (density L) :=
  spatial_priced p pack fun i m a _ => cheap (test i m a) size

end
end Voronoi.Orders
