import Voronoi.Exposure.Standard
import Voronoi.Subsets.Tag

/-!
# Counting with a list of parameters for each pair and spatial position
-/

namespace Voronoi.Subsets

open Finset Exponent Exponent.Count Nearest Budget Orders Short
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {α β : Type} [Fintype α] [LinearOrder α]
variable {S : Sample R3 χ} {i j T U : Finset S.label} {x y : S.label}
variable {W : Finset (Finset S.label)} {F : Finset (Fin (S.k+2))}
variable {k n b D C K L : ℕ} {u v : ℕ → ℕ} {c : β}
variable {X Y Z : R3} {d h r : ℝ}

variable {P : Test β} {z : Finset S.label → Finset S.label → β}

def Listed (S : Sample R3 χ) (z : Finset S.label → Finset S.label → β) (L : ℕ) :=
  ∀ (e : S.label × S.label) (Z : R3), ∃ B : Finset β, B.card ≤ L ∧
    ∀ i ∈ S.M, ∀ T ⊆ i, e ∈ two T → 3 ≤ T.card →
      (∀ X ∈ Anchors.feet S i, dist Z X ≤ 512*S.d i) → z i T ∈ B

theorem local_colors (h : Listed S z L) : Hulls.Local S (tag S z) (16*L+1) := by
  intro e Z W b
  obtain ⟨B,s,r⟩ := h e Z
  let A := univ (α:=Finset (Fin (S.k+2)))
  have cap : A.card ≤ 16 := by
    rw [show A = univ by rfl,card_univ,Fintype.card_finset,Fintype.card_fin]
    exact Nat.pow_le_pow_right (by decide : 0 < 2) (show S.k+2 ≤ 4 by have := S.small; omega)
  have sub : W ⊆ insert none ((A ×ˢ B).image some) := by
    intro c m
    obtain ⟨i,l,T,t,p,rfl,near⟩ := b c m
    unfold tag
    split
    next n =>
      exact mem_insert_of_mem (mem_image_of_mem _ (mem_product.mpr ⟨mem_univ _,r _ l _ t p n near⟩))
    next => exact mem_insert_self _ _
  refine (card_le_card sub).trans ((card_insert_le _ _).trans (Nat.add_le_add_right
    (card_image_le.trans ?_) _))
  rw [card_product]
  exact Nat.mul_le_mul cap s

theorem count (stable : Stable P) (b : Guard.Bound (χ:=χ) (Valid P)) :
    ∃ v, Repetition.Small v ∧ ∀ (S : Sample R3 χ)
      (z : Finset S.label → Finset S.label → β) (L : ℕ), Assigned S P z → Listed S z L →
    S.M.card ≤ (support S.M).card * ((L+1)*v (levels S.n)) := by
  obtain ⟨V⟩ := Exposure.motions χ
  obtain ⟨u,s,r⟩ := bills stable b
  obtain ⟨v,p,t⟩ := Hulls.count V (s.add (Repetition.Small.const 1))
  refine ⟨_,(Repetition.Small.const 16).mul p,?_⟩
  intro S z L f g
  refine (t S (16*L+1) ⟨_,tag S z,local_colors g,projects r f⟩).trans
    (Nat.mul_le_mul_left _ ?_)
  exact (Nat.mul_le_mul_right _ (show 16*L+1+1 ≤ (L+1)*16 by omega)).trans_eq (by ring)

end
end Voronoi.Subsets
