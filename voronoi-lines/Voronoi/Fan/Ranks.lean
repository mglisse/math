import Voronoi.Fan.Basic

/-!
# Averaging a choice of first label
-/

namespace Voronoi.Fan

open Finset Exponent Exponent.Nearest Arbitrary Set Filter
open scoped Classical Topology
noncomputable section

variable {α : Type} {L B : α → Site R3} {S T U V : Finset α}
variable {i j k l : α} {x y z p v w e : R3} {t r s : ℝ} {a b d m n G : ℕ}

variable [Fintype α]

abbrev Rank (α : Type) [Fintype α] := α ≃ Fin (Fintype.card α)

def orders (α : Type) [Fintype α] := (Finset.univ : Finset (Rank α))

theorem has_orders (α : Type) [Fintype α] : 0 < (orders α).card :=
  card_pos.mpr ⟨Fintype.equivFin α,mem_univ _⟩

def First (T : Finset α) (i : α) (ρ : Rank α) := ∀ j ∈ T, ρ i ≤ ρ j

theorem same_first {ρ : Rank α} (mi : i ∈ T) (mj : j ∈ T)
    (hi : First T i ρ) (hj : First T j ρ) : i = j :=
  ρ.injective ((hi _ mj).antisymm (hj _ mi))

theorem swap_first (mi : i ∈ T) (mj : j ∈ T) :
    ((orders α).filter (First T i)).card ≤ ((orders α).filter (First T j)).card := by
  let s := Equiv.swap i j
  refine Finset.card_le_card_of_injOn (fun ρ : Rank α => s.trans ρ) ?_ ?_
  · intro ρ m
    refine mem_filter.mpr ⟨mem_univ _,fun l ml => ?_⟩
    simp only [s,Equiv.trans_apply,Equiv.swap_apply_right]
    apply (mem_filter.mp m).2
    rw [Equiv.swap_apply_def]
    split_ifs <;> assumption
  intro ρ _ τ _ eq
  apply Equiv.ext
  intro l
  obtain ⟨u,rfl⟩ := s.surjective l
  exact DFunLike.congr_fun eq u

theorem first_rate (h : T.Nonempty) (sub : S ⊆ T) (rich : T.card ≤ d*S.card)
    (P : Rank α → Prop) (works : ∀ i ∈ S, ∀ ρ, First T i ρ → P ρ) :
    (orders α).card ≤ d * ((orders α).filter P).card := by
  obtain ⟨j,mj⟩ := h
  let b := ((orders α).filter (First T j)).card
  have l : (orders α).card ≤ T.card*b := by
    refine pay_flat (P:=fun ρ i => First T i ρ) ?_ (fun _ m => swap_first m mj)
    intro ρ _
    exact T.exists_min_image ρ ⟨j,mj⟩
  have u : S.card*b ≤ ((orders α).filter P).card := by
    have e : S.card*b ≤ ∑ i ∈ S, ((orders α).filter (First T i)).card := by
      simpa only [sum_const,smul_eq_mul] using
        (Finset.sum_le_sum (s:=S) (fun i m => swap_first mj (sub m)))
    rw [transpose] at e
    refine e.trans ?_
    have f (ρ) (_ : ρ ∈ orders α) :
        (S.filter fun i => First T i ρ).card ≤ if P ρ then 1 else 0 := by
      split_ifs with p
      · apply Finset.card_le_one.mpr
        intro a ha b hb
        obtain ⟨a₁,a₂⟩ := mem_filter.mp ha
        obtain ⟨b₁,b₂⟩ := mem_filter.mp hb
        exact same_first (sub a₁) (sub b₁) a₂ b₂
      · have z : S.filter (fun i => First T i ρ) = ∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro a m
          obtain ⟨a₁,a₂⟩ := mem_filter.mp m
          exact p (works a a₁ ρ a₂)
        rw [z,Finset.card_empty]
    simpa only [sum_boole,Nat.cast_id] using Finset.sum_le_sum f
  exact l.trans ((Nat.mul_le_mul_right _ rich).trans
    ((mul_assoc _ _ _).le.trans (Nat.mul_le_mul_left _ u)))

end
end Voronoi.Fan
