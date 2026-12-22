import Voronoi.Precision.Square

/-!
# Charging each pair for the occupied bands only
-/

namespace Voronoi.Precision

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z z' x' y' : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {a t h w p g : Finset S.label → ℝ}
variable {f : ℕ → ℕ} {root : Finset S.label → Finset S.label}
open Breadth Paths
variable {tag : Keys S n} {axis : Fin n → R3}
variable {b : Frame R3} {B₁ B₂ : Site R3} {D₀ : R3} {α β γ : ℝ}

variable {ι : Type} [LinearOrder ι] {M₀ : Finset (Finset ι)}
variable {r₀ : Finset ι → ℕ} {u₀ : ι × ι → ℕ}

theorem fees (c : ∀ i ∈ M₀, ∀ e ∈ two i, r₀ i ≤ u₀ e)
    (test : ∀ j, (M₀.filter (fun i => r₀ i = j)).card ≤
      (Count.support (M₀.filter (fun i => r₀ i = j))).card * n) :
    M₀.card ≤ (∑ e ∈ Count.support M₀, (u₀ e+1))*n := by
  let V := M₀.image r₀
  let W := Count.support M₀
  have a (j) : (M₀.filter (fun i => r₀ i = j)).card ≤
      (∑ e ∈ W, if j ≤ u₀ e then 1 else 0)*n := by
    refine (test j).trans (Nat.mul_le_mul_right _ ?_)
    rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
    apply card_le_card
    intro e m
    obtain ⟨i,mi,t⟩ := mem_biUnion.mp m
    obtain ⟨v,h⟩ := mem_filter.mp mi
    exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨i,v,t⟩,h ▸ c _ v _ t⟩
  have b := sum_le_sum (s:=V) (fun j _ => a j)
  rw [sum_card_fiberwise_eq_card_filter,filter_true_of_mem (by
    exact fun _ h => mem_image_of_mem r₀ h),← sum_mul,sum_comm] at b
  refine b.trans (Nat.mul_le_mul_right _ (sum_le_sum (fun e _ => ?_)))
  rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
  conv_rhs => rw [← card_range (u₀ e+1)]
  exact card_le_card (fun _ m => mem_range.mpr (Nat.lt_succ_iff.mpr (mem_filter.mp m).2))

end
end Voronoi.Precision
