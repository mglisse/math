import Voronoi.Deadline.Choose

/-!
# Lifting selected records to actual marks
-/

namespace Voronoi.Deadline

open Finset Timeline Endpoint Joint Menu Tickets Lookup
open scoped Classical
noncomputable section

variable {α β γ ι κ : Type} {s t l k m n b C D L r h M : ℕ}
variable {u : ι → ℕ} {i j w : ι} {f : Family u α β}
variable {d : α → Bool} {v : α} {a : Bool} {e : β}

variable {last : ι → ι} {color : ι → κ}

theorem lift [DecidableEq κ] (S : Finset ι) (g : ι → κ) (T : Finset κ)
    (sub : T ⊆ S.image g) :
    ∃ B ⊆ S, Set.InjOn g ↑B ∧ B.image g = T ∧ B.card = T.card := by
  rcases isEmpty_or_nonempty ι with z|z
  · have eq : S = ∅ := eq_empty_iff_forall_notMem.mpr fun i => isEmptyElim i
    have e : T = ∅ := subset_empty.mp (by simpa [eq] using sub)
    simp [e,eq]
  choose! p mem exact_name using fun t h => mem_image.mp (sub (show t ∈ T from h))
  have one : Set.InjOn g ↑(T.image p) := by
    intro i hi j hj h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hj
    rw [exact_name _ hx,exact_name _ hy] at h
    rw [h]
  have eq : (T.image p).image g = T := by
    rw [image_image]
    exact (image_congr (fun t m => exact_name t m)).trans image_id
  exact ⟨T.image p,image_subset_iff.mpr mem,one,eq,(card_image_of_injOn one).symm.trans
    (congrArg card eq)⟩

variable [Fintype ι] [LinearOrder ι]
variable {P : α → Finset (Date u)} {A : β → Finset ι}

def touched (f : Family u α β) (last : ι → ι) (P : α → Finset (Date u)) (e : β) :=
  univ.filter fun i => f.row i = e ∧ Hit f last P i

def flags (f : Family u α β) (last : ι → ι) (color : ι → κ) (P : α → Finset (Date u)) (e : β) :=
  (touched f last P e).image color

def missing (f : Family u α β) (last : ι → ι) (P : α → Finset (Date u)) (e : β) :=
  univ.filter fun i => f.row i = e ∧ ¬ Hit f last P i

def vacant (f : Family u α β) (last : ι → ι) (P : α → Finset (Date u)) (e : β) :=
  (missing f last P e).image (day u)

omit [LinearOrder ι] in
theorem hit_flag (h : Hit f last P i) (color : ι → κ) :
    color i ∈ flags f last color P (f.row i) :=
  mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,rfl,h⟩)

omit [LinearOrder ι] in
theorem outside (h : ¬Hit f last P i) : day u i ∈ vacant f last P (f.row i) :=
  mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,rfl,h⟩)

end
end Voronoi.Deadline
