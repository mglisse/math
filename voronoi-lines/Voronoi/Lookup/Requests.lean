import Voronoi.Lookup.Order

/-!
# One representative of each row and time
-/

namespace Voronoi.Lookup

open Finset Timeline Endpoint Joint Menu Tickets
open scoped Classical
noncomputable section

variable {α β γ ι κ : Type} {s t l k m n b C D L r h M : ℕ}
variable {u : ι → ℕ} {i j w : ι} {f : Family u α β}
variable {d : α → Bool} {v : α} {a : Bool} {e : β}

variable [Fintype ι] [LinearOrder ι]
variable {P : α → Finset ι} {A : β → Finset ι}

def group (f : Family u α β) (i : ι) :=
  univ.filter (fun j => f.row j = f.row i ∧ u j = u i)

def pick (f : Family u α β) (i : ι) :=
  (group f i).min' ⟨i,mem_filter.mpr ⟨mem_univ _,rfl,rfl⟩⟩

theorem pick_spec (f : Family u α β) (i : ι) : f.row (pick f i) = f.row i ∧ u (pick f i) = u i :=
  (mem_filter.mp (show pick f i ∈ group f i from min'_mem _ _)).2

theorem pick_eq (x : f.row i = f.row j) (y : u i = u j) : pick f i = pick f j := by
  have eq : group f i = group f j := by simp only [group,x,y]
  unfold pick
  congr 1

theorem pick_pick (f : Family u α β) (i : ι) : pick f (pick f i) = pick f i :=
  pick_eq (pick_spec f i).1 (pick_spec f i).2

def requests (f : Family u α β) (e : β) :=
  univ.filter fun i => f.row i = e ∧ pick f i = i

theorem mem_requests : i ∈ requests f e ↔ f.row i = e ∧ pick f i = i :=
  mem_filter.trans (and_iff_right (mem_univ _))

theorem asked (f : Family u α β) (i : ι) : pick f i ∈ requests f (f.row i) :=
  mem_requests.mpr ⟨(pick_spec f i).1,pick_pick f i⟩

theorem unique (f : Family u α β) (e : β) : Set.InjOn u ↑(requests f e) := by
  intro i m j n h
  obtain ⟨x,a⟩ := mem_requests.mp m
  obtain ⟨y,b⟩ := mem_requests.mp n
  exact a.symm.trans ((pick_eq (x.trans y.symm) h).trans b)

theorem select (o : Order f d) (sub : ∀ e, A e ⊆ requests f e)
    (sep : ∀ e a, let v := side a (f.port e)
      Separated ((A e).image (o.slot v)) (P v)) : f.Select d A (o.marks P) := by
  have y (e) (i) (m : i ∈ A e) : f.row i = e := (mem_requests.mp (sub e m)).1
  refine ⟨y,fun e => (unique f e).mono (sub e),?_⟩
  intro e a i m j n l
  have x := o.same_row a ((y e i m).trans (y e j n).symm) l
  rw [vertex,y e i m] at x
  exact o.funds _ _ x (sep e a) m n

end
end Voronoi.Lookup
