import Voronoi.ThinCodes.Bands
import Voronoi.ContactOrder.Reach

/-!
# Bounding continuing edges at their opposite end
-/

namespace Voronoi.ThinCodes

open Finset Exponent Exponent.Count Compression SmallStars
open scoped Classical
noncomputable section

variable {Z β α : Type} {E F H W U : Finset Z} {V : Bool → Z → β} {l : Z → α × α}
variable {a o : Bool} {e x y z u v : Z} {L J n m : ℕ} {P R : Z → Z → Prop}
variable {X γ : Type} {K η R₀ δ θ : ℝ} {D : Z → ℝ} {k : ℕ}

def Large (D : Z → ℝ) (M : ℝ) (x y : Z) := M*D x ≤ D y

def Close (D : Z → ℝ) (θ : ℝ) (x y : Z) := D x ≤ (1+θ)*D y

variable {M : ℝ}

theorem limited (p : ¬More V E a (Large D M) e) (h : x ∈ E) (s : V a e = V a x) :
    D x ≤ M*D e := (lt_of_not_ge fun d => p ⟨x,h,s,d⟩).le

theorem degree (p : Few V E a (Close D θ) (Large D M))
    (u : ∀ e ∈ E, 0 < D e) (big : 0 < M) (small : 0 < θ) {c : ℝ → Fin n}
    (code : ∀ x y, ‖x‖ ≤ M → ‖y‖ ≤ M → c x = c y → ‖x-y‖ < θ/M)
    (s : U ⊆ E) (m : Meet V U a)
    (own : ∀ e ∈ U, ¬ More V E a (Large D M) e)
    (other : ∀ e ∈ U, More V E (!a) (Large D M) e) :
    U.card ≤ n*2 := by
  have cmp (e) (h : e ∈ U) (x) (l : x ∈ U) : D x ≤ M*D e :=
    limited (own _ h) (s l) (m _ h _ l)
  rcases U.eq_empty_or_nonempty with z|⟨e,h⟩
  · rw [z,card_empty]; exact Nat.zero_le _
  let f (z) := c (D z/D e)
  have norm (z) (l : z ∈ U) : ‖D z/D e‖ ≤ M := by
    have r := u _ (s l)
    have b := u _ (s h)
    rw [Real.norm_eq_abs,abs_of_pos (by positivity),div_le_iff₀ b]
    exact cmp _ h _ l
  have q (i : Fin n) : (U.filter fun z => f z = i).card ≤ 2 := by
    let W := U.filter fun z => f z = i
    have b : W ⊆ U := filter_subset _ _
    refine p W (b.trans s) (m.sub b) ?_ (fun _ k => other _ (b k))
    intro x l y r
    exact ContactOrder.close_ratio big small (u _ (s h)) (cmp _ (b r) _ h)
      (code _ _ (norm _ (b l)) (norm _ (b r))
        ((mem_filter.mp l).2.trans (mem_filter.mp r).2.symm))
  have g := sum_fiberwise U f (fun _ => (1:ℕ))
  simp only [sum_const,smul_eq_mul,mul_one] at g
  rw [← g]
  simpa only [card_univ,Fintype.card_fin,smul_eq_mul] using
    sum_le_card_nsmul univ _ 2 (fun i _ => q i)

end
end Voronoi.ThinCodes
