import Voronoi.Endpoint.Laminar

/-!
# Event cells along a label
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
variable {U V Z : Finset ι}

namespace Grid

variable (g : Grid p) (P : α → Finset ι)

def bin (x : α) (t : ℕ) (i : ι) :=
  (P x).filter fun j => g.center x t j = g.center x t i

theorem member : j ∈ g.bin P x t i ↔ j ∈ P x ∧ g.center x t j = g.center x t i :=
  mem_filter

theorem bin_sub (x : α) (t : ℕ) (i : ι) : g.bin P x t i ⊆ P x := filter_subset _ _

theorem of_event (m : i ∈ P x) (t : ℕ) : i ∈ g.bin P x t i :=
  (g.member P).mpr ⟨m,rfl⟩

theorem same_bin (c : g.center x t i = g.center x t j) :
    g.bin P x t i = g.bin P x t j := by rw [bin,bin,c]

theorem grow_bin (x : α) (i : ι) (h : s ≤ t) : g.bin P x s i ⊆ g.bin P x t i :=
  fun _ m => (g.member P).mpr ⟨((g.member P).mp m).1,g.coarser h ((g.member P).mp m).2⟩

theorem extend_bin (h : s ≤ t) (m : (g.bin P x s i ∩ g.bin P x t j).Nonempty) :
    g.bin P x s i ⊆ g.bin P x t j := by
  obtain ⟨l,a⟩ := m
  obtain ⟨b,c⟩ := mem_inter.mp a
  have eq := (g.coarser h ((g.member P).mp b).2).symm.trans ((g.member P).mp c).2
  exact (g.grow_bin P x i h).trans (g.same_bin P eq).subset

def family (x : α) :=
  (P x).powerset.filter fun V => V.Nonempty ∧ ∃ t i, g.bin P x t i = V

theorem family_iff : V ∈ g.family P x ↔ V.Nonempty ∧ ∃ t i, g.bin P x t i = V := by
  refine ⟨fun h => (mem_filter.mp h).2,fun m => mem_filter.mpr ⟨mem_powerset.mpr ?_,m⟩⟩
  obtain ⟨t,i,rfl⟩ := m.2
  exact g.bin_sub P _ _ _

theorem family_sub (h : V ∈ g.family P x) : V ⊆ P x :=
  mem_powerset.mp (mem_filter.mp h).1

theorem bin_mem (h : (g.bin P x t i).Nonempty) : g.bin P x t i ∈ g.family P x :=
  (g.family_iff P).mpr ⟨h,_,_,rfl⟩

theorem laminar (m : U ∈ g.family P x) (n : V ∈ g.family P x) (b : (U ∩ V).Nonempty) :
    U ⊆ V ∨ V ⊆ U := by
  obtain ⟨_,s,i,rfl⟩ := (g.family_iff P).mp m
  obtain ⟨_,t,j,rfl⟩ := (g.family_iff P).mp n
  rcases le_total s t with e|e
  · exact .inl (g.extend_bin P e b)
  · rw [inter_comm] at b
    exact .inr (g.extend_bin P e b)

theorem family_card (x : α) : (g.family P x).card ≤ 2*(P x).card := by
  rcases (P x).eq_empty_or_nonempty with h|h
  · have t : g.family P x = ∅ := by
      by_contra! p
      obtain ⟨V,m⟩ := p
      have q := ((g.family_iff P).mp m).1.mono (g.family_sub P m)
      exact q.ne_empty h
    simp [t]
  have v := nested_count h (V := g.family P x)
    (fun _ m => ⟨((g.family_iff P).mp m).1,g.family_sub P m⟩)
    (fun _ m _ n => g.laminar P m n)
  omega

end Grid

end
end Voronoi.Endpoint
