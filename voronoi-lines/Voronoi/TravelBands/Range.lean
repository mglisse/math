import Voronoi.TravelBands.Keys

/-!
# Radius ranges beyond two reserved observations
-/

namespace Voronoi.TravelBands

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder Breadth Travel ChordSpeed Synchrony OffsetWalks Opposed
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {S : Sample R3 χ} {F : S.label → S.label → Prop}
variable {U : R3} {b n m q h : ℕ} {T A : ℝ} {a : Bool} {σ : Bool → Bool}
variable {x y : S.label} {I J : Finset S.label} {e f : Edges F}
variable {i j : Fin n} {R : Ribbon.Rows S F n}
variable {B : ℕ} {k : Edges F} {V : Motion χ} {s : Fin b → Fin n}
variable {L H : Fin b → ℝ}

structure Range (S : Sample R3 χ) {F : S.label → S.label → Prop} (R : Ribbon.Rows S F n)
    (i : Fin n) (A : ℝ) (s : Fin b → Fin n) (L H : Fin b → ℝ) : Prop where
  pos : 0 < A
  lo : ∀ t, 0 < L t
  fit : ∀ t, L t ≤ H t
  cover : ∀ t e, S.r (R (s t) e) ∈ Set.Icc (L t) (H t)
  small : ∀ t e, 10000000000000000*A ≤ S.r (R (s t) e)
  after : ∀ t, i < s t
  gap : ∀ ⦃t u⦄, t < u → 10000000000000000*H t ≤ L u

theorem ranges [Nonempty (Edges F)] (p : Board S T U σ F R) (l : i < j)
    (start : ∀ t, j < s t) (ord : StrictMono s) :
    ∃ A L H, (∀ e, S.r (R j e) ≤ A) ∧ Range S R i A s L H := by
  let f (t : Fin n) (e : Edges F) := S.r (R t e)
  obtain ⟨e,g⟩ := Finite.exists_max (f j)
  choose x u using fun t => Finite.exists_min (f (s t))
  choose y v using fun t => Finite.exists_max (f (s t))
  exact ⟨f j e,fun t => f (s t) (x t),fun t => f (s t) (y t),g,
    S.positive_r _ (p.rows.hit _ _).mem,fun t => S.positive_r _ (p.rows.hit _ _).mem,
    fun t => u _ _,fun t w => ⟨u t w,v t w⟩,fun t w => p.jump (start t) e w,
    fun t => l.trans (start t), fun _ _ z => p.jump (ord z) _ _⟩

end
end Voronoi.TravelBands
