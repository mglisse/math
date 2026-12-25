import Voronoi.ShortCore.Long

/-!
# Testing only the long chords after subsampling
-/

namespace Voronoi.ShortCore

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable Compression ForwardFeet PlaneCopies Tier Towers
open scoped Classical
noncomputable section

variable {d n m b h L J k : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E H : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G c η : ℝ} {i j : Fin n} {r s : Fin (S.k+2)}
variable {T : Table S Z n} {U N : R3} {t : Fin b ↪o Fin n}
variable {c₀ σ ξ : ℝ} {a₁ a₂ : Bool} {B : R3}
variable {M B₀ B₁ : ℕ} {u₀ v₀ : ℕ → ℕ}

def span (b k : ℕ) := b*(k+2)+1

theorem sample : ∃ t : Fin b ↪o Fin (span b k), (∀ i, k < (t i).val) ∧
    ∀ ⦃i j⦄, i < j → (t i).val+k+1 < (t j).val := by
  let f (i : Fin b) : Fin (span b k) :=
    ⟨(i.val+1)*(k+2),Nat.lt_succ_of_le (Nat.mul_le_mul_right (k+2) i.isLt)⟩
  have sm : StrictMono f := fun _ _ h => Nat.mul_lt_mul_of_pos_right (Nat.succ_lt_succ h)
    (Nat.succ_pos _)
  refine ⟨OrderEmbedding.ofStrictMono f sm,?_,?_⟩
  · intro i
    change k < (i.val+1)*(k+2)
    rw [Nat.succ_mul]; omega
  intro i j h
  have z := Nat.mul_le_mul_right (k+2) (Nat.succ_le_succ (show i.val+1 ≤ j.val from h))
  rw [Nat.succ_mul (i.val+1)] at z
  exact z

/-- Only graphs with both the separation factor and the ratio of
core chord to travel at least 2^k have to be tested. -/
def Check (S : Sample R3 (some d)) (h L b k J : ℕ) :=
  ∀ {Z β : Type} [Fintype Z] {V : Bool → Z → β} {E : Finset Z} {T : Table S Z b},
    Sized S Z h → Valid T V E L (2^k) → Long T E k → ThinAt V E J

theorem apply_check [Fintype Z] (l : 2 ≤ K) (size : Sized S Z h)
    {T : Table S Z (span b k)} (q : Valid T V E L K)
    (p : Long T E k) (w : Check S h L b k J) : ThinAt V E J := by
  obtain ⟨t,a,y⟩ := sample (b:=b) (k:=k)
  exact w size (power_gap q l a y) (p.pick t)

end
end Voronoi.ShortCore
