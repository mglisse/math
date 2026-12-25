import Voronoi.ThinCodes.Values

/-!
# Summing graph estimates over an arbitrary set of classes
-/

namespace Voronoi.ThinCodes

open Finset Exponent Exponent.Count Compression SmallStars
open scoped Classical
noncomputable section

variable {Z β α : Type} {E F H W U : Finset Z} {V : Bool → Z → β} {l : Z → α × α}
variable {a o : Bool} {e x y z u v : Z} {L J n m : ℕ} {P R : Z → Z → Prop}
variable {X γ : Type} {K η R₀ δ θ : ℝ} {D : Z → ℝ} {k : ℕ}

open Log.Cut.Overlap (Thin mass)

theorem by_code (f : Z → γ) (b : ∀ a x, (values E f (V a) x).card ≤ n)
    (test : ∀ F ⊆ E, F.Nonempty → (∀ e ∈ F, ∀ w ∈ F, f e = f w) → ThinAt V F J) :
    ThinAt V E (J*n) := by
  let B (y) := E.filter fun e => f e = y
  have fee (y) (h : y ∈ E.image f) : (B y).card ≤ J*mass (B y) (V false) (V true) := by
    obtain ⟨e,m,rfl⟩ := mem_image.mp h
    exact test (B _) (filter_subset _ _) ⟨e,mem_filter.mpr ⟨m,rfl⟩⟩
      (fun _ i _ j => (mem_filter.mp i).2.trans (mem_filter.mp j).2.symm)
  have size := sum_fiberwise_of_maps_to (s:=E) (t:=E.image f) (g:=f)
    (fun z h => mem_image_of_mem _ h) (fun _ => (1:ℕ))
  simp only [sum_const,smul_eq_mul,mul_one] at size
  unfold ThinAt Thin
  refine size.symm.le.trans ((sum_le_sum fee).trans ?_)
  rw [← mul_sum,mul_assoc]
  apply Nat.mul_le_mul_left
  unfold mass
  rw [sum_add_distrib,mul_add]
  exact Nat.add_le_add (costs f _ (b false)) (costs f _ (b true))

theorem finite [Fintype γ] (f : Z → γ)
    (test : ∀ F ⊆ E, F.Nonempty → (∀ e ∈ F, ∀ w ∈ F, f e = f w) → ThinAt V F J) :
    ThinAt V E (J*Fintype.card γ) :=
  by_code f (fun _ _ => card_le_univ _) test

end
end Voronoi.ThinCodes
