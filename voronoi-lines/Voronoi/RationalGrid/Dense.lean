import Voronoi.RationalGrid.Open

/-!
# Rational heights, slopes and intercepts form a dense set
-/

namespace Voronoi.RationalGrid

open Finset Slopes
open scoped Classical
noncomputable section

variable {α β γ ι : Type} {K : Type} {p : α → Form} {z : ι → ℝ}

abbrev Input (α ι K : Type) := (ι → K) × (α → K × K)

def cast (q : Input α ι ℚ) : Input α ι ℝ :=
  (fun i => (q.1 i : ℝ),fun e => (((q.2 e).1 : ℝ),((q.2 e).2 : ℝ)))

theorem dense : DenseRange (cast (α:=α) (ι:=ι)) := by
  have d : DenseRange (fun q : ℚ => (q : ℝ)) := Rat.denseRange_cast
  have a : DenseRange (fun f : ι → ℚ => fun i => (f i : ℝ)) :=
    DenseRange.piMap (f:=fun _ : ι => (fun q : ℚ => (q : ℝ))) fun _ => d
  have b : DenseRange (fun f : α → ℚ × ℚ => fun e => (((f e).1 : ℝ),((f e).2 : ℝ))) :=
    DenseRange.piMap
      (f:=fun _ : α => Prod.map (fun q : ℚ => (q : ℝ)) (fun q : ℚ => (q : ℝ)))
      fun _ => d.prodMap d
  exact a.prodMap b

def entries (x : Input α ι ℝ) : ι ⊕ ι × α → ℝ
  | .inl i => x.1 i
  | .inr (i,e) => value (x.2 e) (x.1 i)

theorem cont (j : ι ⊕ ι × α) :
    Continuous (fun x : Input α ι ℝ => entries x j) := by
  rcases j with i|⟨i,e⟩ <;> simp only [entries,value] <;> fun_prop

end
end Voronoi.RationalGrid
