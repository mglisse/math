import Voronoi.TreeBudget.Access

/-!
# Combining the two traversals using the original tree junctions
-/

namespace Voronoi.TreeBudget

open Finset Exponent Exponent.Count Rounding Branches
open scoped Classical
noncomputable section

variable {α ι β γ : Type} [Fintype α] [LinearOrder α] [Fintype ι]
variable [Fintype γ] [PartialOrder γ]
variable {p q : ι → γ} {g : ι → Finset α} {w v : γ → ℕ}
variable {C D F G K L M n m h k : ℕ}

def storage (C F : ℕ) := (bill C + bill C) * (2*(F+1))

theorem service (τ : Tree γ F) (o : Walks w v) (low : ∀ i, p i ≤ q i)
    (size : ∀ i, (g i).card ≤ 4) (pos : 0 < (support (univ.image g)).card)
    (pc : 0 < C) (l : Available g p q w C D) (r : Available g p q v C D) :
    ∃ H out, Service g p q H out ∧
      (∑ e, (H e).card) ≤ storage C F * (support (univ.image g)).card ∧
      ∀ a x, (out a x).card ≤ 2*neighbors D := by
  obtain ⟨G₁,O₁,f,n,b⟩ := access o.left low size pos pc l
  obtain ⟨G₂,O₂,f',n',b'⟩ := access o.right low size pos pc r
  choose H len key using fun e => junctions (δ:=ℕ) τ (G₁ e ∪ G₂ e)
  refine ⟨H,_,join o low f f' key,(sum_le_sum (fun e _ => len e)).trans ?_,fun a x => ?_⟩
  · rw [← sum_mul]
    refine (Nat.mul_le_mul_right _ (sum_le_sum fun e _ => card_union_le (G₁ e) (G₂ e))).trans ?_
    rw [sum_add_distrib]
    exact (Nat.mul_le_mul_right _ (Nat.add_le_add n n')).trans_eq (by unfold storage; ring)
  exact (card_union_le _ _).trans ((Nat.add_le_add (b a x) (b' a x)).trans_eq (two_mul _).symm)

end
end Voronoi.TreeBudget
