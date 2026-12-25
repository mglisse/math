import Voronoi.LocalGrid.Seen

/-!
# From a local split test to repetitions on paths
-/

namespace Voronoi.LocalGrid

open Finset Timeline Endpoint Rounding Log Exponent.Spatial Orders.Space Endpoint.Fork
open scoped Classical
noncomputable section

variable {α ι : Type} [LinearOrder ι]
variable {A B : α × α → Finset ι} {φ : α → ι → ι} {P : α → Finset ι}
variable {E : Type} [MetricSpace E] {S : Finset E} {p : α → ι → E}
variable {k n C D t s r L : ℕ} {K : ℝ} {x y : α} {i j l : ι}
variable {g : Grid p} {a : Bool} {e : α × α}
variable {d h b m R : ℕ} {u v w y' : Fork g A} {F G : Plot (Fork g A)}
variable {S' T : Finset (Fork g A)} {z z' : Tag α ι × Tag α ι} {c : Tag α ι}
variable {H : Finset (Tag α ι × Tag α ι)}
variable {f : Fork g A → Tag α ι × Tag α ι}
variable {U : Finset (α × α)} {q₀ j₀ : ℕ}

variable [Nonempty ι] [Fintype α] [Fintype ι]

omit [Fintype α] in
theorem limit (k : 1 ≤ K) (pack : Packing E (8*K+2) D) (cmp : Comparable p A K)
    (p : 2 ≤ b) (test : Test g A (D*2) b C) (see : ∀ u ∈ T, u.Sees (f u))
    (alone : ∀ t z w, Straddles T f t z → Straddles T f t w →
      labels z = labels w → g.square z t = g.square w t → z = w) :
    LocalWindows.Test id (appear T f level) (T.image f) b C := by
  intro Z β _ e V X _ m tag inj typed order
  refine test _ _ e V X ⟨tag,inj,?_⟩ ?_ typed order
  · intro a z
    apply seen k pack cmp p see alone
    have r (w : (star V a z).image e) : ∃ v, V a v = V a z ∧ e v = w.val := by
      obtain ⟨v,r,t⟩ := mem_image.mp w.property
      exact ⟨v,(mem_filter.mp r).2,t⟩
    choose v r t using r
    refine ⟨fun i w => X i (v w),?_,?_⟩
    · intro i w
      rw [← t]
      exact m i (v w)
    exact fun i j h x y => order a i j h (v x) (v y) ((r x).trans (r y).symm)
  intro i z
  obtain ⟨u,n,l,d⟩ := mem_appear.mp (m i z)
  rw [← d,← l]
  exact (see _ n).mark

end
end Voronoi.LocalGrid
