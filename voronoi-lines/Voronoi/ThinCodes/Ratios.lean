import Voronoi.ThinCodes.Boxes

/-!
# Bounding the number of dyadic classes at a vertex
-/

namespace Voronoi.ThinCodes

open Exponent.Nearest
open Finset Exponent Exponent.Count Compression SmallStars
open scoped Classical
noncomputable section

variable {Z β α : Type} {E F H W U : Finset Z} {V : Bool → Z → β} {l : Z → α × α}
variable {a o : Bool} {e x y z u v : Z} {L J n m : ℕ} {P R : Z → Z → Prop}
variable {X γ : Type} {K η R₀ δ θ : ℝ} {D : Z → ℝ} {k : ℕ}

def ratio (V : Bool → Z → β) (E : Finset Z) (D : Z → ℝ) (M : ℝ) :=
  ∀ a, ∀ e ∈ E, ∀ x ∈ E, V a e = V a x → D e ≤ M*D x

def band (E : Finset Z) (D : Z → ℝ) (t : ℝ) :=
  ∀ e ∈ E, D e ∈ Set.Icc (4*t) (8*t)

theorem ratio.size (q : ratio V E D R₀) (u : ∀ e ∈ E, 0 < D e) (big : R₀ ≤ 2^k)
    (a : Bool) (x : β) : (values E (Dyadic.idx ∘ D) (V a) x).card ≤ k+1 := by
  let W := values E (Dyadic.idx ∘ D) (V a) x
  have inj : Set.InjOn (ContactOrder.cycleIndex k) (W : Set ℤ) := by
    intro i hi j hj eq
    obtain ⟨e,l,c,rfl⟩ := occurs (show i ∈ W from hi)
    obtain ⟨w,r,d,rfl⟩ := occurs (show j ∈ W from hj)
    have f : Dyadic.color k (D e) = Dyadic.color k (D w) := eq
    rcases lt_trichotomy (Dyadic.idx (D e)) (Dyadic.idx (D w)) with t|t|t
    · exact ((Dyadic.gap big (u _ l) (u _ r) f t).not_ge
        (q a _ r _ l (d.trans c.symm))).elim
    · exact t
    · exact ((Dyadic.gap big (u _ r) (u _ l) f.symm t).not_ge
        (q a _ l _ r (c.trans d.symm))).elim
  exact (card_image_of_injOn inj).symm.le.trans ((card_le_univ _).trans_eq (Fintype.card_fin _))

end
end Voronoi.ThinCodes
