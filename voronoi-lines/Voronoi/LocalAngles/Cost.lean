import Voronoi.LocalAngles.Roles

/-!
# An absolute exponent independent of the constants in the angular test
-/

namespace Voronoi.LocalAngles

open Finset Exponent Exponent.Count Nearest Synchrony Exposure Sectors WalkSteps Log.Cut.Overlap ColumnChoices Towers
open scoped Classical
noncomputable section

variable {c ε η J s : ℝ} {d k l m n q r : ℕ} {S : Sample R3 (some d)}
variable {G : S.label → S.label → Prop} {w : Finset S.label → ℝ} {Y : Layout S}
variable {X : LocalSteps S c ε η J s w G n} {L : S.label → Site R3}
variable {E W F B : Finset (S.label × S.label)} {e f : S.label × S.label}
variable {r' b : Fin (S.k+2)} {o : Bool} {t : Fin m → Fin n}

def C (k : ℕ) := max (steps k*22) (16*(8^steps k*(4*(2^(2*k+1)*6+1))))

theorem pos (k : ℕ) : 0 < C k := by
  refine lt_of_lt_of_le ?_ (le_max_left ..)
  unfold steps
  positivity

theorem small (k r : ℕ) : length k r ≤ C k*(r+1) := by
  refine le_trans ?_ (Nat.mul_le_mul_right _ (le_max_left ..))
  rw [mul_assoc]
  exact Nat.mul_le_mul_left _ (by unfold span; omega)

theorem bound (k r : ℕ) : 16*price k r ≤ C k*2^((r+1)*916) := by
  have p : 0 < OffsetWalks.price r := by unfold OffsetWalks.price; positivity
  have e : OffsetTests.expense r ≤ 6*OffsetWalks.price r := by
    unfold OffsetTests.expense
    omega
  have v : ColumnChoices.cost k r ≤ (2^(2*k+1)*6+1)*OffsetWalks.price r := by
    rw [add_mul,one_mul,mul_assoc]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ e) p
  refine le_trans ?_ (Nat.mul_le_mul_right _ (le_max_right ..))
  change 16*(8^steps k * bill k r) ≤ (16*(8^steps k*(4*(2^(2*k+1)*6+1))))*OffsetWalks.price r
  rw [mul_assoc 16 _ _,mul_assoc (8^steps k) _ _,mul_assoc 4 _ _]
  refine Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ?_)
  unfold bill
  omega

theorem measured (X : LocalSteps S c ε η J s w G n) (q : ℕ)
    (ready : LocalFrames.Ready Y c (k+1))
    (many : 2*Fintype.card S.label ≤ tower r) (size : C k*(r+1) ≤ n) :
    Sparse univ G q (C k*2^((r+1)*916)) :=
  (exposed X q ready many ((small k r).trans size)).grow (bound k r)

end
end Voronoi.LocalAngles
