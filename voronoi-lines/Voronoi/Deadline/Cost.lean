import Voronoi.Deadline.Split

/-!
# Only disjoint intervals are needed for filling gaps
-/

namespace Voronoi.Deadline

open Finset Timeline Endpoint Joint Menu Tickets Lookup
open scoped Classical
noncomputable section

variable {α β γ ι κ : Type} {s t l k m n b C D L r h M : ℕ}
variable {u : ι → ℕ} {i j w : ι} {f : Family u α β}
variable {d : α → Bool} {v : α} {a : Bool} {e : β}

variable {last : ι → ι} {color : ι → κ}

variable [Fintype ι]
variable {P : α → Finset (Date u)} {A : β → Finset ι}

theorem gaps (sub : ∀ e, A e ⊆ missing f last P e)
    (one : ∀ e, Set.InjOn (day u) ↑(A e))
    (sep : ∀ e, Separated ((A e).image (day u)) (P (f.port e).2)) :
    Separate f last A P := by
  have row (e) (i) (m : i ∈ A e) : f.row i = e := (mem_filter.mp (sub e m)).2.1
  have event (e) (i) (m : i ∈ A e) (j) (n : j ∈ A e) (l : u i < u j) :
      Inside P (f.port e).2 i j :=
    sep _ _ (mem_image_of_mem _ m) _ (mem_image_of_mem _ n) (day_lt.mpr l)
  refine ⟨row,fun e _ m _ n h => one e m n (Subtype.ext h),?_,event⟩
  intro e i m j n l
  obtain ⟨t,z,x,y⟩ := event e i m j n l
  by_contra! h
  apply (mem_filter.mp (sub e m)).2.2
  rw [Hit,vertex,row e i m]
  exact ⟨t,z,x,y.trans (day_le.mpr h)⟩

theorem free (s : Schedule f last) {t : Date u} (m : t ∈ vacant f last P e) :
    t ∉ P (f.port e).2 := by
  obtain ⟨i,h,rfl⟩ := mem_image.mp m
  obtain ⟨_,r,q⟩ := mem_filter.mp h
  intro p
  apply q
  rw [Hit,vertex,r]
  exact ⟨_,p,le_rfl,day_le.mpr (s.linked i).1⟩

variable [Fintype α] [Fintype β]

theorem vacant_cost (p : Budget f last L M)
    {B : β → Finset (Date u)} (sub : ∀ e, B e ⊆ vacant f last P e)
    (sep : ∀ e, Separated (B e) (P (f.port e).2)) :
    weight B ≤ bill L M (weight P) := by
  choose A a one eq size using fun e => lift (missing f last P e) (day u) (B e) (sub e)
  rw [show weight B = weight A from sum_congr rfl fun e _ => (size e).symm]
  exact p (gaps a one (by intro e; rw [eq]; exact sep _))

end
end Voronoi.Deadline
