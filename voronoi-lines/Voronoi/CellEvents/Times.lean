import Voronoi.PathGrid.Access

/-!
# Keeping only the finite set of occupied times
-/

namespace Voronoi.CellEvents

open Finset Exponent Exponent.Count SpatialTree Exponent.Spatial Branches Timeline
open scoped Classical
noncomputable section

variable {E α : Type} [MetricSpace E] {S : Finset E} {f : Levels S}
variable [Fintype α] {w : Node f → ℕ} {U : Finset (α × α)}
variable {T A B : Finset ℕ} {I : α × α → Finset ℕ} {P : α → Finset ℕ}
variable {F : α × α → Node f → Node f → Prop}
variable {C D K L n m h b : ℕ} {R : ℝ}

def times (T A : Finset ℕ) : Finset ↥T := A.subtype (· ∈ T)

omit [Fintype α] in
theorem mem {i : ↥T} : i ∈ times T A ↔ i.val ∈ A := mem_subtype

omit [Fintype α] in
theorem card (s : A ⊆ T) : (times T A).card = A.card := by
  rw [times,Finset.card_subtype,filter_true_of_mem (fun _ m => s m)]

omit [Fintype α] in
theorem separated (s : Separated A B) (v : B ⊆ T) :
    Separated (times T A) (times T B) := by
  intro i hi j hj lt
  obtain ⟨k,m,p,q⟩ := s i.val (mem.mp hi) j.val (mem.mp hj) lt
  exact ⟨⟨k,v m⟩,mem.mpr m,p,q⟩

theorem charged (s : Charged univ I P) (v : Valid P T) :
    Charged univ (times T ∘ I) (times T ∘ P) :=
  fun e m => ⟨separated (s e m).1 (v _),separated (s e m).2 (v _)⟩

end
end Voronoi.CellEvents
