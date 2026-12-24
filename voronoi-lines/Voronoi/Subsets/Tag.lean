import Voronoi.Subsets.Projection

/-!
# The role set and the parameter give the inner color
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

/-- Pairs need no parameter. -/
def tag (S : Sample R3 χ) (z : Finset S.label → Finset S.label → β)
    (i T : Finset S.label) : Option (Finset (Fin (S.k+2)) × β) :=
  if 3 ≤ T.card then some (T.image S.color,z i T) else none

theorem pairs (h : ∀ T ∈ W, T.card = 2) : W.card ≤ (support W).card := by
  let f (e : S.label × S.label) : Finset S.label := {e.1,e.2}
  have d (T) (m : T ∈ W) (x y : S.label) (a : x ∈ T) (b : y ∈ T) (l : x < y) :
      T ∈ (support W).image f := by
    have e : (x,y) ∈ support W := mem_biUnion.mpr ⟨T,m,mem_two.mpr ⟨a,b,l⟩⟩
    have s : f (x,y) ⊆ T := insert_subset a (singleton_subset_iff.mpr b)
    exact mem_image.mpr ⟨_,e,eq_of_subset_of_card_le s (by simp [f,h _ m,l.ne])⟩
  refine le_trans (card_le_card ?_) (card_image_le (s:=support W) (f:=f))
  intro T m
  obtain ⟨x,a,y,b,l⟩ := one_lt_card.mp (show 1 < T.card by rw [h _ m]; decide)
  rcases l.lt_or_gt with p|p
  · exact d _ m _ _ a b p
  exact d _ m _ _ b a p

def Assigned (S : Sample R3 χ) (P : Test β) (z : Finset S.label → Finset S.label → β) :=
  ∀ i ∈ S.M, ∀ T ⊆ i, 3 ≤ T.card → P (z i T) S.L T (S.X i)

theorem projects (counts : Bill χ P u)
    (h : Assigned S P z) : Hulls.Projects S (tag S z) (u (levels S.n)+1) := by
  rintro (_|⟨F,c⟩) W b
  · refine (pairs (W:=W) ?_).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
    intro T m
    obtain ⟨i,_,_,n,t⟩ := b T m
    by_contra v
    have l : 3 ≤ T.card := by omega
    simp [tag,l] at t
  refine (counts S F c W ?_).trans
    (Nat.mul_le_mul_left _ (Nat.le_succ _))
  intro T m
  obtain ⟨i,l,s,_,t⟩ := b T m
  by_cases n : 3 ≤ T.card
  · simp only [tag,if_pos n,Option.some.injEq,Prod.mk.injEq] at t
    exact ⟨i,l,s,n,t.1,t.2 ▸ h i l T s n⟩
  simp [tag,n] at t

end
end Voronoi.Subsets
