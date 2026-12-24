import Voronoi.Recursive.Ranks

/-!
# All fixed moments of the truncated lists
-/

namespace Voronoi.Recursive

open Finset Timeline Endpoint Log Exponent.Spatial Orders.Space
open scoped Classical
noncomputable section

variable {α ι : Type} [LinearOrder ι]
variable {A B : α × α → Finset ι} {P : α → Finset ι}
variable {k n C D t s r L d h b m R : ℕ} {x y : α} {i j l : ι}
variable {a : Bool} {e : α × α} {U : Finset (α × α)}
variable {z z' : Tag α ι × Tag α ι} {c : Tag α ι}
variable {H : Finset (Tag α ι × Tag α ι)}
variable {E : Type} [MetricSpace E] {p : α → ι → E} {g : Grid p}
variable {K : ℝ} {M : Finset ℕ} {u j₀ : ℕ}

open Agreement

variable [Fintype α] [Fintype ι] [Nonempty ι]
variable (g : Grid p) (P : α → Finset ι)

theorem at_most (T : Finset (Tag α ι)) (sub : T ⊆ g.tags P)
    (room : ∀ c ∈ T, tier c.2 < u) (k r : ℕ) :
    ∑ c ∈ T, (reduced g P (ceiling k r u) c).card^k ≤ 2*weight P*bill k r u := by
  induction r generalizing u T with
  | zero =>
    have t := (card_le_card sub).trans (g.tags_card P)
    refine le_trans (sum_le_card_nsmul _ _ (u^k) ?_) (Nat.mul_le_mul_right _ t)
    exact fun c a => Nat.pow_le_pow_left (g.low_light P (room c a)) k
  | succ r ih =>
    let Z := T.filter fun c => lower k u ≤ tier c.2
    have q : Z ⊆ T := filter_subset _ _
    have hi := g.high P (q.trans sub) (t:=lower k u) (fun _ m => (mem_filter.mp m).2)
    have lo (c) (m : c ∈ T \ Z) : tier c.2 < lower k u :=
      lt_of_not_ge (fun a => (mem_sdiff.mp m).2 (mem_filter.mpr ⟨(mem_sdiff.mp m).1,a⟩))
    rw [← sum_sdiff q,bill,mul_add,mul_one]
    refine Nat.add_le_add (le_trans ?_ (ih _ (sdiff_subset.trans sub) lo))
      ((sum_le_card_nsmul _ _ (2^lower k u) ?_).trans hi)
    · apply sum_le_sum
      intro c m
      simp [reduced,ceiling,(lo c m).not_ge]
    · intro c m
      rw [reduced,ceiling,if_pos (mem_filter.mp m).2]
      exact (Nat.pow_le_pow_left (g.low_light P (room c (q m))) k).trans (sufficient k u)

theorem moments (size : Fintype.card ι ≤ 2^h) (pos : 0 < k) (r : ℕ) :
    ∑ c, (reduced g P (ceiling k r (h+1)) c).card^k ≤ 2*weight P*bill k r (h+1) := by
  refine le_trans (le_of_eq ?_) (at_most g P _ Subset.rfl (fun c _ => all_ranks size c.2) k r)
  refine (sum_subset (subset_univ _) ?_).symm
  intro c _ n
  have a : ¬g.Good P c := mt (g.mem_tags P).mpr n
  simp [reduced,g.light_bad P c _ a,zero_pow pos.ne']

theorem linear (size : Fintype.card ι ≤ 2^h) (pos : 0 < k) (r : ℕ) :
    weight (reduced g P (ceiling k r (h+1))) ≤ 2*weight P*bill k r (h+1) := by
  refine le_trans (sum_le_sum (fun c _ => ?_)) (moments g P size pos r)
  exact Nat.le_self_pow pos.ne' _

end
end Voronoi.Recursive
