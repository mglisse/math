import Voronoi.TreeBudget.Service

/-!
# Counting by a common color at overlapping paths
-/

namespace Voronoi.TreeBudget

open Finset Exponent Exponent.Count Rounding Branches
open scoped Classical
noncomputable section

variable {α ι β γ : Type} [Fintype α] [LinearOrder α] [Fintype ι]
variable [Fintype γ] [PartialOrder γ]
variable {p q : ι → γ} {g : ι → Finset α} {w v : γ → ℕ}
variable {C D F G K L M n m h k : ℕ}

def toll (C D F K : ℕ) :=
  storage C F * (K+1) * (4*(2*neighbors D+1))^2

/-- It suffices to find a small set of records for the marks where
every remaining pair has a point on the path. -/
theorem count (τ : Tree γ F) (o : Walks w v) (low : ∀ i, p i ≤ q i)
    (size : ∀ i, (g i).card = n) (pn : 2 ≤ n) (cap : n ≤ 4) (pc : 0 < C)
    (l : Available g p q w C D) (r : Available g p q v C D) (b : Inner g p q K) :
    (univ.image g).card ≤ (support (univ.image g)).card * toll C D F K := by
  rcases (univ.image g).eq_empty_or_nonempty with e|⟨S,m⟩
  · rw [e,card_empty]; exact Nat.zero_le _
  obtain ⟨i,_,rfl⟩ := mem_image.mp m
  have pos : 0 < (support (univ.image g)).card := by
    obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp
      (show 1 < (g i).card from pn.trans_eq (size i).symm)
    have t := mem_image_of_mem g (mem_univ i)
    apply card_pos.mpr
    rcases ne.lt_or_gt with q|q
    · exact ⟨(x,y),mem_biUnion.mpr ⟨_,t,mem_two.mpr ⟨hx,hy,q⟩⟩⟩
    exact ⟨(y,x),mem_biUnion.mpr ⟨_,t,mem_two.mpr ⟨hy,hx,q⟩⟩⟩
  obtain ⟨H,out,j,s,f⟩ := service τ o low (fun i => (size i).trans_le cap) pos pc l r
  obtain ⟨R,x,z⟩ := b H
  refine (decoded τ low j f x size pn cap).trans ?_
  exact (Nat.mul_le_mul_right _ (Nat.add_le_add (z.trans (Nat.mul_le_mul_right _ s)) s)).trans_eq
    (by unfold toll; ring)

/-- Each pair pays for the colors visible at a single node. The
color of a subset can be chosen independently at each mark. -/
theorem by_color {z : ι → Finset α → β} (τ : Tree γ F) (o : Walks w v) (low : ∀ i, p i ≤ q i)
    (size : ∀ i, (g i).card = n) (pn : 2 ≤ n) (cap : n ≤ 4) (pc : 0 < C)
    (l : Available g p q w C D) (r : Available g p q v C D)
    (b : Spans.Inside g z K) (pay : Overlap g p q z L) :
    (univ.image g).card ≤ (support (univ.image g)).card * toll C D F (L*K) :=
  count τ o low size pn cap pc l r (inner τ b pay low)

end
end Voronoi.TreeBudget
