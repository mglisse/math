import Voronoi.Joint.Scores

/-!
# First disagreement and physical distances on a row
-/

namespace Voronoi.Joint

open Finset Timeline Endpoint Log Exponent.Spatial Orders.Space
open scoped Classical
noncomputable section

variable {α β γ ι κ : Type} {s t l k m n b C D L r h : ℕ}
variable {u : ι → ℕ} {i j w : ι}

namespace Tree

variable [Fintype ι] [LinearOrder ι]
variable (f : Tree u) (d : Bool)

theorem before (a : t ≤ u i) (b : t ≤ u j)
    (same : ∀ s < t, f.room s i = f.room s j) : f.part d i t = f.part d j t := by
  refine sum_congr rfl fun s m => ?_
  have l := mem_range.mp m
  rw [digit,digit,same s l,if_neg (l.trans_le a).ne,if_neg (l.trans_le b).ne]

theorem branch (a : t ≤ u i) (b : t ≤ u j)
    (same : ∀ s < t, f.room s i = f.room s j)
    (lt : label d (f.room t i) < label d (f.room t j)) :
    90 * step ι t ≤ f.pos d j - f.pos d i := by
  have g : (label d (f.room t i) : ℝ) + 1 ≤ label d (f.room t j) := by
    exact_mod_cast Nat.succ_le_iff.mpr lt
  have z : f.digit d i t + 99 ≤ f.digit d j t := by
    unfold digit
    split_ifs <;> linarith [tie_high i,tie_low j]
  have m := (f.estimate d i a).2
  rw [f.before d a b same] at m
  linarith only [m,(f.estimate d j b).1,
    mul_le_mul_of_nonneg_right z (step_pos ι t).le,step_pos ι t]

theorem descent (a : u i < u j) (same : f.room (u i) i = f.room (u i) j) :
    f.pos d j - f.pos d i ∈ Set.Icc (step ι (u i)/2) (2 * step ι (u i)) := by
  have m := f.estimate d i le_rfl
  have n := f.estimate d j a.le
  have h := f.before d le_rfl a.le (fun _ s => f.earlier s.le le_rfl a.le same)
  rw [h,digit,same,if_pos rfl] at m
  rw [digit,if_neg a.ne] at n
  have l := mul_le_mul_of_nonneg_right (tie_high i) (step_pos ι (u i)).le
  have p := mul_nonneg (tie_low i) (step_pos ι (u i)).le
  constructor <;> linarith only [m.1,m.2,n.1,n.2,l,p,step_pos ι (u i)]

theorem precedes (a : u i < u j) (same : f.room (u i) i = f.room (u i) j) :
    f.pos d i < f.pos d j :=
  sub_pos.mp (lt_of_lt_of_le (half_pos (step_pos ι _)) (f.descent d a same).1)

theorem one_leaf (a : u i = u j) (same : f.room (u i) i = f.room (u i) j)
    (lt : i < j) : f.pos d i < f.pos d j := by
  have p := f.before d le_rfl a.le (fun _ s => f.earlier s.le le_rfl a.le same)
  unfold pos
  rw [← a,part_succ,part_succ,p,digit,digit,same,if_pos rfl,if_pos a]
  exact add_lt_add_right (mul_lt_mul_of_pos_right (add_lt_add_right (tie_lt lt) _)
    (step_pos ι _)) _

end Tree

end
end Voronoi.Joint
