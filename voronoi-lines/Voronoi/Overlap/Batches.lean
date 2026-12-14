import Voronoi.Overlap.Tests

/-!
# One reference tuple per vertex at constant cost
-/

namespace Voronoi.Log.Cut.Overlap

open Finset Exponent Exponent.Count
open scoped Classical
noncomputable section

variable {α β γ ι κ : Type} {s t r d n m k b h q : ℕ}

variable {v w : α → β} {E F S T : Finset α} {i : ι} {U W : Finset ι}
variable {e f g a c : α} {z : α → ℝ} {M : ι → Measure β h}
variable {P : ι → α → α → Prop}
variable {D : Data α ι h}

open Tournament

theorem fiber_card (E : Finset α) (v : α → β) (Y : Finset β)
    (sub : E.image v ⊆ Y) :
    E.card = ∑ y ∈ Y, (star E v y).card :=
  card_eq_sum_card_fiberwise (f:=v) (fun _ m => sub (mem_image_of_mem _ m))

variable [Fintype ι]

theorem batch [Nonempty α] (D : Data α ι h) (E : Finset α) (v : α → β)
    (y : β) (W : Finset ι) :
    ∃ (a : Four α) (U : Finset ι) (G : Finset α),
      U ⊆ W ∧ W.card ≤ 36*U.card ∧ G ⊆ star E v y ∧
      (star E v y).card ≤ 16*shrink (Fintype.card ι) + shrink (Fintype.card ι)^2 * G.card ∧
      ∀ e ∈ G, Span D v E e a U := by
  by_cases r : 16*shrink (Fintype.card ι) ≤ (star E v y).card
  · obtain ⟨a,m,U,sub,cu,G,sg,b,l⟩ := D.tournament.outer r (W:=W) (card_le_univ _)
    exact ⟨a,U,G,sub,cu,sg,by omega,fun e he => ⟨star_member (sg he) m,l e he⟩⟩
  let x := Classical.arbitrary α
  exact ⟨((x,x),(x,x)),W,∅,Subset.rfl,by omega,empty_subset _,by omega,by simp⟩

def expand (b r : ℕ) := 16*shrink b + shrink b ^ 2 * (2^b * r)

theorem gather (D : Data α ι h) (v w : α → β) (E : Finset α) (W : Finset ι)
    (small : ∀ F ⊆ E, ∀ U ⊆ W, W.card ≤ 36*U.card →
      ∀ A, Spanned D E v F U A → Thin v w F r) :
    Thin v w E (expand (Fintype.card ι) r) := by
  by_cases n : E.Nonempty
  swap
  · simp [Thin,not_nonempty_iff_eq_empty.mp n]
  haveI : Nonempty α := n.to_subtype.map Subtype.val
  let b := Fintype.card ι
  choose A R G l d sub count fit using fun y => batch D E v y W
  let J := E.filter (fun e => e ∈ G (v e))
  have sj : J ⊆ E := filter_subset _ _
  have sg (y) : G y ⊆ star J v y := by
    intro e he
    obtain ⟨m,u⟩ := mem_filter.mp (sub y he)
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨m,by rw [u];exact he⟩,u⟩
  let H (U : Finset ι) := J.filter (fun e => R (v e) = U)
  have ss (U) : H U ⊆ J := filter_subset _ _
  have gather : Thin v w J (2^b * r) := by
    have card : (@univ (Finset ι) _).card = 2^b := by simp [b]
    rw [← card]
    refine Thin.cover H (fun U _ => ss U) ?_ ?_
    · exact fun e m => ⟨_,mem_univ _,mem_filter.mpr ⟨m,rfl⟩⟩
    intro U _
    by_cases q : (H U).Nonempty
    swap
    · simp [Thin,not_nonempty_iff_eq_empty.mp q]
    obtain ⟨x,m⟩ := q
    have eq := (mem_filter.mp m).2
    refine small _ ((ss U).trans sj) U (eq ▸ l (v x)) (eq ▸ d (v x)) A ?_
    intro e he
    obtain ⟨je,c⟩ := mem_filter.mp he
    rw [← c]
    exact fit _ _ (mem_filter.mp je).2
  have bound : E.card ≤ 16*shrink b * (E.image v).card + shrink b ^ 2 * J.card := by
    calc
      _ = ∑ y ∈ E.image v, (star E v y).card := fiber_card E v _ Subset.rfl
      _ ≤ ∑ y ∈ E.image v, (16*shrink b + shrink b ^ 2 * (star J v y).card) := by
        exact sum_le_sum fun y _ => (count y).trans
          (Nat.add_le_add_left (Nat.mul_le_mul_left _ (card_le_card (sg y))) _)
      _ = _ := by
        rw [sum_add_distrib,sum_const,smul_eq_mul,← mul_sum,← fiber_card J v _ (image_mono _ sj)]
        simp [mul_comm]
  have m : (E.image v).card ≤ mass E v w := Nat.le_add_right _ _
  have j := gather.trans (Nat.mul_le_mul_left _ (mass_mono v w sj))
  unfold Thin expand
  rw [add_mul,mul_assoc (shrink _ ^ 2)]
  exact bound.trans (Nat.add_le_add (Nat.mul_le_mul_left _ m) (Nat.mul_le_mul_left _ j))

end
end Voronoi.Log.Cut.Overlap
