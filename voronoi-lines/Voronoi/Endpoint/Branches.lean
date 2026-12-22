import Voronoi.Endpoint.Changes

/-!
# Branching events are paid for only once over all chains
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

def branches (v : Tag α ι) := g.levels.filter fun t => g.Good P v ∧
  g.rank P v.1 t (ref v) = tier v.2 ∧
  g.bin P v.1 (t-1) (ref v) ≠ g.bin P v.1 t (ref v)

theorem branches_valid : Valid (g.branches P) g.levels :=
  fun _ => filter_subset _ _

def addr (v : Tag α ι) (t : ℕ) : Tag α ι := (v.1,g.bin P v.1 t (ref v))

theorem addr_eq (a : s ∈ g.branches P v) (b : t ∈ g.branches P w)
    (e : g.addr P v s = g.addr P w t) : (v,s) = (w,t) := by
  obtain ⟨av,p,c⟩ := (mem_filter.mp a).2
  obtain ⟨aw,q,d⟩ := (mem_filter.mp b).2
  have f : v = w := by
    let M : Tag α ι → Tag α ι := fun i => (i.1,g.core P i.1 i.2)
    have c0 := congrArg M e
    change g.tag P v.1 s (ref v) = g.tag P w.1 t (ref w) at c0
    rw [g.recover P av p,g.recover P aw q] at c0
    exact c0
  subst w
  have h : g.bin P v.1 s (ref v) = g.bin P v.1 t (ref v) := congrArg Prod.snd e
  have u (i j : ℕ) (l : i < j) (r : g.bin P v.1 i (ref v) = g.bin P v.1 j (ref v)) :
      g.bin P v.1 (j-1) (ref v) = g.bin P v.1 j (ref v) :=
    Subset.antisymm (g.grow_bin P _ _ (by omega))
      (r.symm.subset.trans (g.grow_bin P _ _ (by omega)))
  rcases lt_trichotomy s t with r|r|r
  · exact (d (u _ _ r h)).elim
  · rw [r]
  · exact (c (u _ _ r h.symm)).elim

theorem branches_cost : weight (g.branches P) ≤ 2*weight P := by
  rw [weight,← card_sigma]
  refine le_trans (card_le_card_of_injOn (fun z : Σ _ : Tag α ι, ℕ =>
    g.addr P z.1 z.2) ?_ ?_) (g.all_bins P)
  · intro z m
    have a := (mem_filter.mp (mem_sigma.mp m).2).2.1
    exact mem_filter.mpr ⟨mem_univ _,g.bin_mem P ⟨_,g.of_event P (g.present P a) z.2⟩⟩
  · rintro ⟨v,s⟩ m ⟨w,t⟩ n e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj
      (g.addr_eq P (mem_sigma.mp m).2 (mem_sigma.mp n).2 e)
    rfl

theorem has_branch (h : g.Good P v) (l : s ≤ t)
    (a : g.rank P v.1 s (ref v) = tier v.2) (b : g.rank P v.1 t (ref v) = tier v.2)
    (c : g.bin P v.1 s (ref v) ≠ g.bin P v.1 t (ref v)) :
    ∃ r ∈ g.branches P v, s < r ∧ r ≤ t := by
  obtain ⟨r,x,y,d⟩ := change_exists (fun k => g.bin P v.1 k (ref v)) l c
  have p := le_antisymm ((g.rank_mono P _ _ y).trans_eq b)
    (a.symm.trans_le (g.rank_mono P _ _ x.le))
  exact ⟨r,mem_filter.mpr ⟨g.change_level P d,h,p,d⟩,x,y⟩

end Grid

end
end Voronoi.Endpoint
