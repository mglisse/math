import Voronoi.Orchard.Ceiling

/-!
# Recording changes of rank on a whole interval
-/

namespace Voronoi.Orchard

open Finset Synchrony
open scoped Classical
noncomputable section

variable {a b c d i j k l r s t u n m h p q M : ℕ} {A B : Finset ℕ}
open Repetition (row bits bits_large)
open Endpoint (Grid tier ref)

variable {x : Point M} {v : Chain M}

def changes (r : ℕ) (A : Finset ℕ) (v : Chain M) :=
  levelsOf (Recursive.reduced (grid M) (entries M A) (cap r M) v)

theorem Occupied.change (o : Occupied A x i) (h : i ≤ j) (l : j ≤ k)
    (e : step r M (depthRank A x i) = step r M (depthRank A x k))
    (p : depthRank A x j < depthRank A x k) :
    ∃ t ∈ changes r A (name A x i), j < t ∧ t ≤ k := by
  let v := name A x i
  have g : (grid M).Good (entries M A) v := (grid M).good _ o
  have y := o.rank_eq h
  have z := o.rank_eq (h.trans l)
  have f : (grid M).rank (entries M A) v.1 (j+1) (ref v) <
      (grid M).rank (entries M A) v.1 (k+1) (ref v) :=
    y.trans_lt (p.trans_eq z.symm)
  obtain ⟨d,a,b,c⟩ := (grid M).changed _ (d := cap r M (tier v.2)) g f (fun _ => by
    change (grid M).rank (entries M A) (name A x i).1 _ (ref (name A x i)) <
      cap r M (tier (name A x i).2)
    rw [z,o.tier_eq]
    exact step_below (rank_room ..) e)
  exact ⟨d-1,mem_image.mpr ⟨d,a,rfl⟩,by omega,by omega⟩

theorem changes_total (b : bits M ≤ Towers.tower r + 1) (A : Finset ℕ) :
    ∑ v : Chain M, (changes r A v).card^(r+1) ≤ 2*A.card*price r := by
  refine le_trans ?_ ((Recursive.moments (grid M) (entries M A) (size M) (by omega : 0 < r+1)
    r).trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ (mass _ _)) (bill b)))
  exact sum_le_sum fun _ _ => Nat.pow_le_pow_left card_image_le _

end
end Voronoi.Orchard
