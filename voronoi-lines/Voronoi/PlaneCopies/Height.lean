import Voronoi.GraphCopies.Transfer
import Voronoi.CoreTable.Test
import Voronoi.TravelRate.Stars

/-!
# The number of possible edge indices costs a bounded number of tower levels
-/

namespace Voronoi.PlaneCopies

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies Compression Exposure.Flow Towers
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E H : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G c η : ℝ} {i j : Fin n} {r s : Fin (S.k+2)}
variable {T : Table S Z n} {U N : R3} {t : Fin b ↪o Fin n}

open ContactOrder (Time)

def rounds (h : ℕ) := logStar h + 11

theorem height_product (a : logStar n ≤ k) (b : logStar m ≤ k) : logStar (n*m) ≤ k+2 := by
  let t := max n m
  have v : logStar t ≤ k := by unfold t; rw [height_mono.map_max]; exact max_le a b
  have u := Nat.mul_le_mul (le_max_left n m) (le_max_right n m)
  have w : n*m ≤ 2*(t*t) :=
    u.trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 2))
  exact (height_le (w.trans (AffineWalks.square t))).trans (Nat.add_le_add_right v 2)

variable {α ι : Type} [Fintype α] [Fintype ι]

theorem slots_of_card (u : Fintype.card α ≤ 2^h) (v : Fintype.card ι ≤ 2^h) :
    logStar (LocalRings.slots α ι) ≤ logStar h + 8 := by
  have a : logStar (Fintype.card α) ≤ logStar h+1 :=
    (height_mono u).trans (height_exp _)
  have b := (height_mono v).trans (height_exp _)
  have c := (height_exp (Fintype.card ι)).trans (Nat.add_le_add_right b 1)
  have j := height_product (a.trans (Nat.le_succ _)) c
  have t := height_product j j
  have y := height_product b b
  simp only [LocalRings.slots,LocalGrid.Name,Endpoint.Tag,Fintype.card_prod,Fintype.card_finset]
  exact height_product t (y.trans (by omega))

theorem enough_of_card [Fintype Z] (u : Fintype.card α ≤ 2^h) (v : Fintype.card ι ≤ 2^h)
    (l : Fintype.card Z ≤ LocalRings.slots α ι) :
    logStar (Fintype.card (Bool × Z))+2 ≤ rounds h := by
  rw [Fintype.card_prod,Fintype.card_bool]
  have z := (height_mono l).trans (slots_of_card u v)
  have w := (height_mono (twice_le_pow (Fintype.card Z))).trans (height_exp _)
  unfold rounds
  omega

theorem slots (u : S.n ≤ 2^h) (v : Fintype.card (Time S) ≤ 2^h) :
    logStar (LocalRings.slots S.label (Time S)) ≤ logStar h + 8 :=
  slots_of_card (α:=S.label) u v

theorem enough [Fintype Z] (u : S.n ≤ 2^h) (v : Fintype.card (Time S) ≤ 2^h)
    (l : Fintype.card Z ≤ LocalRings.slots S.label (Time S)) :
    logStar (Fintype.card (Bool × Z))+2 ≤ rounds h :=
  enough_of_card (α:=S.label) u v l

end
end Voronoi.PlaneCopies
