import Voronoi.LocalKeys.Changes

/-!
# A positive dilation preserves the test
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

variable [NormedAddCommGroup U] [NormedSpace ℝ U]

theorem Test.dilate (s : Test M p h L n J K) (k : 0 ≤ K) (d : 0 < t) :
    Test M (fun i => t • p i) h L n J K := by
  intro Z β _ V E T size g
  exact s size (g.project k d (fun _ _ _ _ => (Overlay.distance d _ _).symm.le)
    (fun _ _ _ => (Overlay.distance d _ _).symm))

theorem prepare [Finite α] (s : Test M p h L n J K) (k : 0 ≤ K) (R : ℝ) :
    ∃ q : Finset α → U, Test M q h L n J K ∧ (∀ i j, q i = q j ↔ p i = p j) ∧
      ∀ i j, q i ≠ q j → R ≤ dist (q i) (q j) := by
  letI : Fintype α := Fintype.ofFinite _
  obtain ⟨t,d,y⟩ := Overlay.separate p R
  refine ⟨_,s.dilate k d,fun _ _ =>
    ⟨Overlay.injective d,fun h => congrArg (t • ·) h⟩,?_⟩
  exact fun i j l => y i j (fun r => l (congrArg (t • ·) r))

end
end Voronoi.LocalKeys
