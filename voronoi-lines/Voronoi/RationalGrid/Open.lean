import Voronoi.Slopes.Change

/-!
# Preserving finitely many strict comparisons by an open condition
-/

namespace Voronoi.RationalGrid

open Finset Slopes
open scoped Classical
noncomputable section

variable {α β γ ι : Type} {K : Type} {p : α → Form} {z : ι → ℝ}

def Keeps (x y : γ → ℝ) := ∀ i j, x i < x j → y i < y j

theorem is_open [Finite γ] [TopologicalSpace β] (F : β → γ → ℝ)
    (u : ∀ i, Continuous fun b => F b i) (x : γ → ℝ) :
    IsOpen {b | Keeps x (F b)} := by
  simp only [Keeps,Set.setOf_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    isOpen_iInter_of_finite fun _ => isOpen_lt (u i) (u j)

theorem approx [Finite γ] [TopologicalSpace β] (f : K → β) (d : DenseRange f)
    (F : β → γ → ℝ) (u : ∀ i, Continuous fun b => F b i) (x : β) :
    ∃ y, Keeps (F x) (F (f y)) :=
  d.exists_mem_open (is_open F u (F x)) ⟨x,fun _ _ h => h⟩

end
end Voronoi.RationalGrid
