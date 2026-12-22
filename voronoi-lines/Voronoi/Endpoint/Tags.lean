import Voronoi.Endpoint.Ranks

/-!
# Reference events for the projected chains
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

def ref [Nonempty ι] (v : Tag α ι) :=
  if h : v.2.Nonempty then h.choose else Classical.arbitrary ι

omit [LinearOrder ι] in
theorem ref_mem [Nonempty ι] {v : Tag α ι} (h : v.2.Nonempty) : ref v ∈ v.2 := by
  rw [ref,dif_pos h]
  exact h.choose_spec

namespace Grid

variable (g : Grid p) (P : α → Finset ι) {U V : Finset ι} {v : Tag α ι}

def Good (v : Tag α ι) := g.Last P v.1 v.2

theorem good (m : (g.bin P x t i).Nonempty) : g.Good P (g.tag P x t i) :=
  (g.core_spec P (g.bin_mem P m)).1

theorem tag_tier (m : (g.bin P x t i).Nonempty) :
    tier (g.tag P x t i).2 = g.rank P x t i := (g.core_spec P (g.bin_mem P m)).2.2

theorem last_core (l : g.Last P x U) : g.core P x U = U := by
  obtain ⟨a,b,c⟩ := g.core_spec P l.1
  exact l.2 _ a.1 b c

theorem stable (m : (g.bin P x s i).Nonempty) (h : s ≤ t)
    (q : g.center x t i = g.center x t j)
    (r : g.rank P x s i = g.rank P x t j) :
    g.tag P x s i = g.tag P x t j := by
  have l := (g.grow_bin P x i h).trans (g.same_bin P q).subset
  exact Prod.ext rfl (g.core_eq P (g.bin_mem P m) (g.bin_mem P (m.mono l)) l r)

variable [Nonempty ι]

theorem reference (h : g.Good P v) : ref v ∈ v.2 := ref_mem ((g.family_iff P).mp h.1).1

theorem present (h : g.Good P v) : ref v ∈ P v.1 :=
  g.family_sub P h.1 (g.reference P h)

theorem attached (m : (g.bin P x t i).Nonempty) :
    ref (g.tag P x t i) ∈ g.bin P x t i :=
  (g.core_spec P (g.bin_mem P m)).2.1 (g.reference P (g.good P m))

theorem loc (m : (g.bin P x t i).Nonempty) :
    g.center x t (ref (g.tag P x t i)) = g.center x t i :=
  ((g.member P).mp (g.attached P m)).2

theorem located (m : (g.bin P x t i).Nonempty) :
    g.rank P x t (ref (g.tag P x t i)) = tier (g.tag P x t i).2 :=
  (congrArg tier (g.same_bin P (g.loc P m))).trans (g.tag_tier P m).symm

theorem recover (h : g.Good P v) (q : g.rank P v.1 t (ref v) = tier v.2) :
    g.tag P v.1 t (ref v) = v := by
  have a := g.of_event P (g.present P h) t
  have b := g.bin_mem P (show (g.bin P v.1 t (ref v)).Nonempty from ⟨_,a⟩)
  have s : v.2 ⊆ g.bin P v.1 t (ref v) := by
    rcases g.laminar P h.1 b ⟨ref v,mem_inter.mpr ⟨g.reference P h,a⟩⟩ with r | r
    · exact r
    · exact (h.2 _ b r q).symm.subset
  exact Prod.ext rfl ((g.core_eq P h.1 b s q.symm).symm.trans (g.last_core P h))

end Grid

end
end Voronoi.Endpoint
