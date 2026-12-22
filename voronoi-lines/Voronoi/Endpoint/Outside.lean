import Voronoi.Endpoint.Due

/-!
# At most one discarded occurrence on each side of an unchanged event cell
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

variable (g : Grid p)

def outside (A : α × α → Finset ι) (e : α × α) (a : Bool) (i : ι) (s t : ℕ) :=
  (A e).filter fun j =>
    g.center (side a e) t j = g.center (side a e) t i ∧
    g.center (side a e) s j ≠ g.center (side a e) s i

theorem across_outside (c : g.Due A P)
    (q : g.bin P (side a e) s i = g.bin P (side a e) t i)
    (u : j ∈ g.outside A e a i s t) (v : l ∈ g.outside A e a i s t)
    (d : g.time (side a e) j < g.time (side a e) l) :
    g.time (side a e) j < g.time (side a e) i ∧ g.time (side a e) i < g.time (side a e) l := by
  obtain ⟨mj,hj,sj⟩ := mem_filter.mp u
  obtain ⟨ml,hl,sl⟩ := mem_filter.mp v
  obtain ⟨k,mk,p,r⟩ := c e a j mj l ml d
  have b := (g.between _ _ _ _ p r t (hj.trans hl.symm)).symm.trans hj
  have z := ((g.member P).mp (q.symm ▸ ((g.member P).mpr ⟨mk,b⟩))).2
  exact ⟨lt_of_not_ge (fun w => sj (g.between _ _ _ _ w p s z.symm).symm),
    lt_of_not_ge (fun w => sl ((g.between _ _ _ _ r w s z).symm.trans z))⟩

theorem outside_card (c : g.Due A P)
    (q : g.bin P (side a e) s i = g.bin P (side a e) t i) :
    (g.outside A e a i s t).card ≤ 2 := by
  let f := fun j => decide (g.time (side a e) j < g.time (side a e) i)
  refine (card_le_card_of_injOn (t := univ) f (fun _ _ => mem_univ _) ?_).trans_eq
    (by simp)
  intro j u l v d
  by_contra x
  have z : g.time (side a e) j ≠ g.time (side a e) l :=
    fun p => x ((g.clock _).injective p)
  rcases lt_or_gt_of_ne z with y|y
  · obtain ⟨l,r⟩ := g.across_outside c q u v y
    simp [f,l,r.not_gt] at d
  · obtain ⟨l,r⟩ := g.across_outside c q v u y
    simp [f,l,r.not_gt] at d

end Grid

end
end Voronoi.Endpoint
