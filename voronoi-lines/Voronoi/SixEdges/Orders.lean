import Voronoi.Exponent.Extremes
import Voronoi.Exponent.AnnularUniform

/-!
# Consecutive blocks and three spokes with continuations
-/

namespace Voronoi.SixEdges

open Finset Exponent Exponent.Count Exponent.Nearest
open scoped Classical
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {χ : Option ℕ} {S : Sample E χ} {q n m D : ℕ} {G : TestGraph S q}

theorem split_of_ordered {ι α : Type} {V : Finset ι} {t : ι → ℝ} {a : ι → α}
    {F : α → ι → ℝ} (p : Comparisons.UniqueWins V a F) (s : Comparisons.Ordered V t F)
    (i j : α) (d : i ≠ j) : Height.Split V t a i j := by
  have gap (x) (m : x ∈ V) (l : a x = i) (y) (u : y ∈ V) (r : a y = j) :
      F i y - F j y < F i x - F j x := by
    obtain rfl := l
    obtain rfl := r
    exact (sub_neg.mpr (p y u _ d.symm)).trans (sub_pos.mpr (p x m _ d))
  rcases s i j d with c|c
  · exact .inr fun y u r x m l => lt_of_not_ge fun h => (gap x m l y u r).not_ge (c x m y u h)
  · exact .inl fun x m l y u r => lt_of_not_ge fun h => (gap x m l y u r).not_ge (c y u x m h)

/-- Along one ordering of the chosen edges, both sets of labels
occur in consecutive blocks. -/
def Blocks (G : TestGraph S q) :=
  ∃ t : G.edge → ℝ, Comparisons.Consecutive G.edges t G.l ∧
    ∀ i j, i ≠ j → Height.Split G.edges t G.m i j

/-- Only the first and last left blocks which meet a right block can
also meet a different right block. -/
def Ends {α : Type} (F : α → α → Prop) :=
  ∀ y, ∀ U : Finset α, (∀ x ∈ U, F x y ∧ ∃ z, F x z ∧ y ≠ z) → U.card ≤ 2

theorem Blocks.ends (w : Blocks G) : Ends G.Has := by
  obtain ⟨t,c,d⟩ := w
  exact G.extremes (· ≠ ·) t c (fun i j h => d i j (fun e => h (congrArg G.j e)))

end
end Voronoi.SixEdges
