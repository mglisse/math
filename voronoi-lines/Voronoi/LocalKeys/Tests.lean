import Voronoi.LocalKeys.Gaps

/-!
# The local spatial test on a common position
-/

namespace Voronoi.LocalKeys

open Finset Exponent Exponent.Count StarTriples Compression Towers
open scoped Classical
noncomputable section

variable {α β γ Z : Type} [LinearOrder α]
variable {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {M N : Finset (Finset α)} {i j : Finset α}
variable {n m b c h k L J D : ℕ} {a : Bool} {K G R t : ℝ}
variable {U Y : Type} {p q : Finset α → U} {w : Finset α → Y}
variable {T : Rows α Z n}

/-- A graph test may use the iterated logarithm of its number of edges. -/
def Size (Z : Type) [Fintype Z] (h : ℕ) :=
  logStar (Fintype.card (Bool × Z))+2 ≤ PlaneCopies.rounds h

def Test (M : Finset (Finset α)) (p : Finset α → U) [MetricSpace U]
    (h L n J : ℕ) (K : ℝ) :=
  ∀ {Z β : Type} [Fintype Z] {V : Bool → Z → β} {E : Finset Z} {T : Rows α Z n},
    Size Z h → Gaps M p T V E L K → ThinAt V E J

/-- The tested position determines the requested attribute. -/
def Realizes (M : Finset (Finset α)) (r : Finset α → γ) (U : Type) [MetricSpace U]
    (h L n J : ℕ) (K : ℝ) :=
  ∃ p : Finset α → U, Test M p h L n J K ∧ ∀ i ∈ M, ∀ j ∈ M, p i = p j → r i = r j

variable [MetricSpace U]

namespace Test

variable (s : Test M p h L n J K)
include s

theorem sub (d : N ⊆ M) : Test N p h L n J K :=
  fun r a => s r (a.enlarge d)

theorem gap (d : K ≤ G) : Test M p h L n J G :=
  fun r a => s r (a.weaken d)

theorem raise (d : J ≤ D) : Test M p h L n D K :=
  fun r a => (s r a).trans (Nat.mul_le_mul_right _ d)

theorem longer (d : n ≤ m) : Test M p h L m J K :=
  fun r a => s r (a.pick (Fin.castLEOrderEmb d))

end Test

end
end Voronoi.LocalKeys
