import Voronoi.Endpoint.Light

/-!
# Amortizing a polynomial cost per change list
-/

namespace Voronoi.Endpoint

open Finset Timeline Rounding Log Exponent.Spatial Orders.Space
open scoped Classical
noncomputable section

variable {α ι : Type} [LinearOrder ι]
variable {A B : α × α → Finset ι} {φ : α → ι → ι} {P : α → Finset ι}
variable {E : Type} [MetricSpace E] {S : Finset E} {p : α → ι → E}
variable {k n C D t s r u L : ℕ} {K : ℝ} {x y : α} {i j l : ι}
variable {g : Grid p} {a : Bool} {e : α × α}

namespace Grid

variable [Fintype α] [Fintype ι] [Nonempty ι] (g : Grid p) (P : α → Finset ι)
variable {v w : Tag α ι}

variable {d h : ℕ}

theorem moments (b : Fintype.card ι ≤ 2^h) (u : h^k ≤ 2^d) (q : 0 < k) :
    (∑ v, (g.light P d v).card^k) ≤ 2*weight P*(d^k+1) := by
  let T := g.tags P
  let Z := T.filter fun v => d ≤ tier v.2
  have sub : Z ⊆ T := filter_subset _ _
  let f := fun v => (g.light P d v).card^k
  have e : ∑ v, f v = ∑ v ∈ T, f v := by
    refine (sum_subset (subset_univ T) ?_).symm
    intro v _ n
    have a : ¬g.Good P v := mt (g.mem_tags P).mpr n
    simp [f,g.light_bad P v d a,zero_pow q.ne']
  have high : ∑ v ∈ Z, f v ≤ 2*weight P := by
    have x := g.high P sub (t := d) (fun _ m => (mem_filter.mp m).2)
    exact (sum_le_card_nsmul Z f _ (fun v _ =>
      (Nat.pow_le_pow_left (g.max_light P b d v) k).trans u)).trans x
  have low : ∑ v ∈ T \ Z, f v ≤ 2*weight P*d^k := by
    have z := (card_le_card (show T \ Z ⊆ g.tags P from sdiff_subset)).trans (g.tags_card P)
    refine le_trans (sum_le_card_nsmul _ f _ ?_) (Nat.mul_le_mul_right _ z)
    intro v m
    obtain ⟨a,n⟩ := mem_sdiff.mp m
    have l : tier v.2 < d := lt_of_not_ge (fun r => n (mem_filter.mpr ⟨a,r⟩))
    exact Nat.pow_le_pow_left (g.low_light P l) k
  change ∑ v, f v ≤ _
  rw [e,← sum_sdiff sub, mul_add,mul_one]
  exact Nat.add_le_add low high

theorem light_cost (b : Fintype.card ι ≤ 2^h) (u : h ≤ 2^d) :
    weight (g.light P d) ≤ 2*weight P*(d+1) := by
  simpa only [weight,pow_one] using g.moments P b
    (show h^1 ≤ 2^d by simpa using u) one_pos

end Grid

end
end Voronoi.Endpoint
