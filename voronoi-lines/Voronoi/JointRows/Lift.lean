import Voronoi.JointRows.Test
import Voronoi.Joint.Lift
import Voronoi.LocalRings.Layers

/-!
# Single exponential cost on a matching
-/

namespace Voronoi.JointRows

open Finset Timeline Endpoint Log Exponent.Spatial Orders.Space Joint Exponent.Count
open scoped Classical
noncomputable section

variable {α β γ ι κ : Type} {s t l k m n b C D L r h : ℕ}
variable {u : ι → ℕ} {i j w : ι}

open Joint.Family

def payment (b r h : ℕ) :=
  LocalJumps.factor (cap (8*4+2)) (layers b) (r+1) (3*h) (3*h)

variable {f : Family u α β} {d : α → Bool} {v : γ → α} {name : γ × γ → β}
variable {U : Finset (γ × γ)}
variable {A : β → Finset ι} {P : α → Finset ι} {e : γ × γ}
variable [Fintype ι] [LinearOrder ι]

variable [Fintype γ] [Nonempty ι]

theorem count (g : f.Matching U v name) (s : f.Select d A P)
    (test : Test f b Joint.copies C)
    (size : Fintype.card γ ≤ 2^h) (card : Fintype.card ι ≤ 2^h) (r : ℕ) :
    (∑ e ∈ U, (A (name e)).card) ≤
      payment b r h * (U.card + C * weight (P ∘ v)) := by
  let p := f.coord d ∘ v
  obtain ⟨G,ord⟩ := lineGrid (p:=p) (fun x => (f.tree _).injective _)
  have m := g.comparable s
  have sub (e) (n : (active U name A e).Nonempty) : e ∈ U := (member.mp n.choose_spec).1
  have cmp := matches_comparable m (fun x y n =>
    Finset.eq_empty_iff_forall_notMem.mpr fun i a => g.apart _ _ (sub _ n) (member.mp a).1)
  have z := geometric g test m sub (fun e i a => s.used _ i (member.mp a).2)
  have q := LocalRings.Geometric.test (by norm_num : (1:ℝ) ≤ 4) cmp (by norm_num : (1:ℝ) ≤ 100)
    (packed _) z G
  have n : G.levels.card ≤ 2^(3*h) := by
    refine G.levels_card.trans ((Nat.mul_le_mul size (Nat.mul_le_mul card card)).trans_eq ?_)
    rw [mul_comm 3,pow_mul]; ring
  have e := LocalJumps.occurrence_count (by norm_num : (1:ℝ) ≤ 4) (packed _) cmp
    (g.paid s G ord) (Grid.required_two _ (Nat.succ_pos _)) q n
    (card.trans (Nat.pow_le_pow_right (by decide) (by omega : h ≤ 3*h))) sub (r+1)
  refine le_trans ?_ e
  unfold Timeline.mass
  apply le_trans _ (sum_le_sum_of_subset (subset_univ U))
  refine sum_le_sum fun i hi => ?_
  rw [active,if_pos hi]

end
end Voronoi.JointRows
