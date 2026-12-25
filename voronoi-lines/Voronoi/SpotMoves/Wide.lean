import Voronoi.SpotMoves.Pick

/-!
# Transferring local separation to both contacts of the retained events
-/

namespace Voronoi.SpotMoves

open Finset Exponent Exponent.Count Nearest Exponent.Spatial CoreTable PlaneCopies Compression Anchors Orders.Space NodeRings
open scoped Classical
noncomputable section

variable {d n m b h L J k q D : ℕ} {S : Sample R3 (some d)}
variable {Z β ι : Type} {V : Bool → Z → β} {e z : Z}
variable {K G ε : ℝ} {a : Bool} {i j : Fin n} {u : ι → R3}
variable {O : Z → R3} {X : Fin n → Z → R3} {Y : Fin n → Z → ι}
variable {A : Finset R3} {f : Anchors.Grid A} {w : R3 → ℕ}
variable {s : ℕ} {small : s < 4} {flags : ℕ → R3 → Bool}
variable {P : S.label × S.label → Finset ι}
variable {r : S.label × S.label → ι → Finset S.label} {l : Z → S.label × S.label}


variable {X₁ : Fin (length D b) → Z → R3} {Y₁ : Fin (length D b) → Z → ι}
variable {T : Table S Z b}

variable [Fintype Z] {i₀ j₀ : Fin b}

theorem Chosen.wide (t : Chosen T V L D O X₁ K) (k : 1 < K)
    (v : V a e = V a z) (lt : i₀ < j₀) (o a₀ : Bool) :
    K*dist (contact T i₀ e o) (O z) ≤ 48*dist (contact T j₀ z a₀) (O z) := by
  have p := zero_le_one.trans k.le
  have x := mul_le_mul_of_nonneg_left (t.range i₀ e o).2 p
  have y := mul_le_mul_of_nonneg_left (dist_triangle (contact T i₀ e o) (O e) (O z)) p
  have u := t.close a z e v.symm (first D j₀)
  rw [dist_comm (O z) (O e)] at u
  linarith only [x,y,u,t.later a e z v _ _ (gap D lt),(t.range j₀ z a₀).1]

theorem Chosen.moves (t : Chosen T V L D O X₁ K) (k : 1 < K) (big : 1000 ≤ ε*K) :
    RadialMoves.Moves T V univ L O ε := by
  refine ⟨t.toSeen,?_,?_⟩
  · intro e _ i o
    rw [RadialMoves.step,RadialMoves.jump,←dist_eq_norm]
    linarith only [(t.range i e o).1,t.pos (first D i) e]
  intro a e _ z _ same i j lt o y
  rw [RadialMoves.step,RadialMoves.jump,←dist_eq_norm,←dist_eq_norm]
  apply le_of_mul_le_mul_left _ (zero_lt_one.trans k)
  linarith only [t.wide k same lt o y,
    mul_le_mul_of_nonneg_right big (dist_nonneg (x:=contact T j z y) (y:=O z)),
    dist_nonneg (x:=contact T j z y) (y:=O z)]

end
end Voronoi.SpotMoves
