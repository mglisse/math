import Voronoi.Endpoint.Recovery
import Voronoi.Orders.Space.Ranks

/-!
# Simultaneous construction of all the local orders
-/

namespace Voronoi.Endpoint

open Finset Timeline Rounding Log Exponent.Spatial Orders.Space
open scoped Classical
noncomputable section

variable {α ι : Type} [Fintype α] [Fintype ι] [LinearOrder ι]
variable {A B : α × α → Finset ι} {φ : α → ι → ι} {P : α → Finset ι}
variable {E : Type} [MetricSpace E] {S : Finset E} {p : α → ι → E}
variable {k n C D t s r u L : ℕ} {K : ℝ} {x y : α} {i j l : ι}

/-- Sort a finite list by injective integer keys, keeping the same set of indices. -/
theorem permutation (g : ι → ℕ) (h : Function.Injective g) :
    ∃ v : ι ≃ ι, ∀ i j, v i ≤ v j ↔ g i ≤ g j := by
  let T := (univ : Finset ι).image g
  let w := univ.orderIsoOfFin (α := ι) (show (univ : Finset ι).card = T.card from
    (card_image_of_injective _ h).symm)
  let r (i : ι) : Fin T.card := ⟨index T (g i),index_lt (mem_image_of_mem _ (mem_univ i))⟩
  let v (i : ι) := (w (r i)).val
  have cmp (i j) : v i ≤ v j ↔ g i ≤ g j := by
    change w (r i) ≤ w (r j) ↔ _
    rw [w.le_iff_le]
    exact (index_strict T).le_iff_le (mem_image_of_mem _ (mem_univ _))
      (mem_image_of_mem _ (mem_univ _))
  have inj : Function.Injective v := fun i j e =>
    h (le_antisymm ((cmp i j).mp e.le) ((cmp j i).mp e.ge))
  exact ⟨Equiv.ofBijective v (Finite.injective_iff_bijective.mp inj),cmp⟩

/-- All orders use the same scales. The marks themselves are named by ι,
and every label uses its own permutation of ι as time. -/
structure Grid (p : α → ι → E) where
  S : Finset E
  root : NetTree S
  mem : ∀ x i, p x i ∈ S
  distinct : ∀ x, Function.Injective (p x)
  clock : α → ι ≃ ι
  between : ∀ x i j l, clock x i ≤ clock x j → clock x j ≤ clock x l →
    ∀ t, root.point t (p x i) = root.point t (p x l) →
      root.point t (p x i) = root.point t (p x j)

theorem grid (d : ∀ x, Function.Injective (p x)) : Nonempty (Grid p) := by
  let T := (univ : Finset α).biUnion fun x => univ.image (p x)
  have m (x i) : p x i ∈ T := mem_biUnion.mpr
    ⟨x,mem_univ _,mem_image_of_mem _ (mem_univ _)⟩
  obtain ⟨f⟩ := NetTree.exists_on T
  obtain ⟨r,h⟩ := ranks f
  choose v cmp using fun x => permutation (r ∘ p x)
    (fun i j e => d x (h.inj (m x i) (m x j) e))
  exact ⟨T,f,m,d,v,fun x i j l a b t => h.between t (Nat.zero_le _)
    _ (m x i) _ (m x j) _ (m x l) ((cmp x i j).mp a) ((cmp x j l).mp b)⟩

def Comparable (p : α → ι → E) (B : α × α → Finset ι) (K : ℝ) : Prop :=
  ∀ x y i j, (i ∈ B (x,y) ∨ i ∈ B (y,x)) → (j ∈ B (x,y) ∨ j ∈ B (y,x)) →
    dist (p x i) (p x j) ≤ K * dist (p y i) (p y j)

end
end Voronoi.Endpoint
