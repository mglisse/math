import Voronoi.Endpoint.Views

/-!
# Every long series of splits on a fixed chain meets a branching event
-/

namespace Voronoi.Endpoint

open Finset Timeline Rounding Log Exponent.Spatial Orders.Space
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

namespace Fork

variable [Nonempty ι] [Fintype α] [Fintype ι]

omit [Fintype α] [Fintype ι] in
theorem aligned (q : g.Due A P) (h : v.name P a = c) :
    g.rank P c.1 v.level (ref c) = tier c.2 := by
  subst c
  exact g.located P (g.active q v a)

theorem one_chain (k : 1 ≤ K) (pack : Packing E (8*K+2) D)
    (cmp : Comparable p A K) (q : g.Due A P)
    (see : ∀ v ∈ T, v.Sees z) (same : ∀ v ∈ T, v.name P a = side a z)
    (p : freeOn T level (g.branches P (side a z))) :
    T.card ≤ D*2+3 := by
  rcases T.eq_empty_or_nonempty with h|h
  · simp [h]
  obtain ⟨u,i,l⟩ := exists_min_image T level h
  obtain ⟨v,j,r⟩ := exists_max_image T level h
  have inj : Set.InjOn level (↑T : Set (Fork g A)) :=
    fun _ m _ n => distinguish (see _ m) (see _ n)
  rw [← card_image_of_injOn inj]
  refine g.span (z := z) (a := a) k pack cmp q (mem_image_of_mem _ i) (mem_image_of_mem _ j) ?_ ?_ ?_
  · intro t m
    obtain ⟨w,n,rfl⟩ := mem_image.mp m
    exact ⟨l _ n,r _ n⟩
  · intro t m
    obtain ⟨w,n,rfl⟩ := mem_image.mp m
    exact (see _ n).mark
  · have x := own q u a
    rw [same _ i] at x
    by_contra e
    obtain ⟨t,m,b,c⟩ := g.has_branch P x (l _ j) (aligned q (same _ i)) (aligned q (same _ j)) e
    rcases p _ i _ j with s|s
    · exact b.not_ge (c.trans_eq s.symm)
    · exact s _ m ((min_le_left _ _).trans b.le) (c.trans (le_max_right _ _))

theorem few_pairs (k : 1 ≤ K) (pack : Packing E (8*K+2) D)
    (cmp : Comparable p A K) (q : g.Due A P) (T : Finset (Fork g A)) :
    fewInGap T (pair P) level (g.branches P) id (D*2+3) := by
  intro U _ z same a p
  rw [image_id]
  refine one_chain k pack cmp q ?_ ?_ p
  · intro v m
    rw [← same v m]
    exact own_pair q v
  · intro v m
    rw [← same v m,pair_side]

end Fork

end
end Voronoi.Endpoint
