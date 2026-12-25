import Voronoi.LocalWindows.Sizes
import Voronoi.Recursive.Full

/-!
# Graph tests with a separate depth order at each vertex
-/

namespace Voronoi.LocalGrid

open Finset Timeline Endpoint Rounding Log Exponent.Spatial Orders.Space Endpoint.Fork
open scoped Classical
noncomputable section

variable {α ι : Type} [LinearOrder ι]
variable {A B : α × α → Finset ι} {φ : α → ι → ι} {P : α → Finset ι}
variable {E : Type} [MetricSpace E] {S : Finset E} {p : α → ι → E}
variable {k n C D t s r L : ℕ} {K : ℝ} {x y : α} {i j l : ι}
variable {g : Grid p} {a : Bool} {e : α × α}
variable {d h b m R : ℕ} {u v w y' : Fork g A} {F G : Plot (Fork g A)}
variable {S' T : Finset (Fork g A)} {z z' : Tag α ι × Tag α ι} {c : Tag α ι}
variable {H : Finset (Tag α ι × Tag α ι)}
variable {f : Fork g A → Tag α ι × Tag α ι}
variable {U : Finset (α × α)} {q₀ j₀ : ℕ}

abbrev Name (α ι : Type) := Tag α ι × Tag α ι

def star {Z β : Type} [Fintype Z] (V : Bool → Z → β) (a : Bool) (z : Z) :=
  univ.filter fun w => V a w = V a z

structure CopiesAt {Z β : Type} [Fintype Z] (e : Z → Name α ι)
    (V : Bool → Z → β) (L : ℕ) : Prop where
  tags : ∀ a z w, V a z = V a w → side a (e z) = side a (e w)
  unique : ∀ a z w, V a z = V a w → e z = e w → z = w
  stars : ∀ a z, Copies ((star V a z).image e) L

/-- Each row gives one witnessed split per edge. Rows are ordered on every star. -/
def Test [Nonempty ι] (g : Grid p) (A : α × α → Finset ι) (L b C : ℕ) :=
  ∀ (Z β : Type) [Fintype Z] (e : Z → Name α ι) (V : Bool → Z → β)
    (X : Fin b → Z → ℕ), CopiesAt e V L → (∀ i z, g.mark A (e z) (X i z)) →
    (∀ i, Function.Injective (fun z => (e z,X i z))) → LocalWindows.Ordered X V →
    Fintype.card Z ≤ C * ((univ.image (V false)).card + (univ.image (V true)).card)

theorem subcopies (c : Copies H L) {J : Finset (Name α ι)} (p : J ⊆ H) :
    Copies J L :=
  fun a x y => (card_le_card (filter_subset_filter _ p)).trans (c a x y)

end
end Voronoi.LocalGrid
