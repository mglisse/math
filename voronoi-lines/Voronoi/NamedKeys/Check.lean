import Voronoi.StarSelect.Sync
import Voronoi.LocalKeys.Pieces

/-!
# Local tests with a prescribed name at each vertex
-/

namespace Voronoi.NamedKeys

open Finset Exponent Exponent.Count StarTriples Compression Towers LocalKeys
open scoped Classical
noncomputable section

variable {α β γ Z : Type} [LinearOrder α]
variable {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {M N : Finset (Finset α)} {i j : Finset α}
variable {n m b c h k L J D : ℕ} {a : Bool} {K G R t : ℝ}
variable {U Y : Type} {p q : Finset α → U} {w : Finset α → Y}
variable {T : Rows α Z n}
variable {κ : Type} {name : α → α → κ}

/-- The extra premise is preserved when edges are deleted or rows
are picked. Thus it can be used solely in the outer part of a product. -/
def Check (name : α → α → κ) (M : Finset (Finset α)) (p : Finset α → U) [MetricSpace U]
    (h L n J : ℕ) (K : ℝ) :=
  ∀ {Z β : Type} [Fintype Z] {V : Bool → Z → β} {E : Finset Z} {T : Rows α Z n},
    Size Z h → StarSelect.Synced name V E T.l → Gaps M p T V E L K → ThinAt V E J

def Places (name : α → α → κ) (M : Finset (Finset α)) (r : Finset α → γ)
    (U : Type) [MetricSpace U] (h L n J : ℕ) (K : ℝ) :=
  ∃ p : Finset α → U, Check name M p h L n J K ∧ ∀ i ∈ M, ∀ j ∈ M, p i = p j → r i = r j

variable [MetricSpace U]

theorem Check.gap (s : Check name M p h L n J K) (d : K ≤ G) :
    Check name M p h L n J G :=
  fun r v a => s r v (a.weaken d)

theorem Check.sub (s : Check name M p h L n J K) (d : N ⊆ M) :
    Check name N p h L n J K :=
  fun r v a => s r v (a.enlarge d)

theorem of_test (s : Test M p h L n J K) : Check name M p h L n J K :=
  fun r _ a => s r a

end
end Voronoi.NamedKeys
