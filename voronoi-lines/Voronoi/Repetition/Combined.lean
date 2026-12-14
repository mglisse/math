import Voronoi.Repetition.Logarithms
import Voronoi.Exposure.Payment

/-!
# One iterated logarithm for every residual cost
-/

namespace Voronoi.Repetition

open Finset Timeline
open scoped Classical
noncomputable section

variable {α β ι : Type} [Fintype α] [LinearOrder ι]
variable {A : α × α → Finset ι} {E F : Finset (α × α)} {P : α → Finset ι}
variable {T S U : Finset ι} {v w z : List Bool} {a c : Bool}
variable {b d h i j k l m n p q r s t D B X Y : ℕ}

open Short Exponent Exponent.Budget Exposure

theorem smaller {f : ℕ → ℕ} (p : Short.Slow f) :
    ∃ k : ℕ, ∀ h d, d ≤ h → f d ≤ (Nat.log 2 h+2)^k := by
  obtain ⟨k,s⟩ := (Small.costs p).bound
  exact ⟨k,fun h d l => (s d).trans (Nat.pow_le_pow_left
    (Nat.add_le_add_right (Nat.log_mono_right l) _) _)⟩

theorem diagrams
    (generic : Feasible (χ:=none) d (fun _ _ => True))
    (tested : Feasible (χ:=some Germ.limit) d (fun _ _ => True)) :
    ∃ (C : ℝ) (k : ℕ), 0 < C ∧
    ∀ L : Finset (AffineSubspace ℝ R3), L.Nonempty →
    (∀ i ∈ L, Module.finrank ℝ i.direction = 1) →
    (lineDiagram L).Finite ∧ (lineMemberships L).Finite ∧ (lineIncidences L).Finite ∧
      ((lineDiagram L).ncard : ℝ) + (lineMemberships L).ncard + (lineIncidences L).ncard ≤
        C * (L.card:ℝ)^2 * (1+Real.log (L.card:ℝ))^d *
          (1+Real.log (1+Real.log (L.card:ℝ)))^k := by
  obtain ⟨f,x,g⟩ := generic_envelope generic
  obtain ⟨l,y,t⟩ := record_envelope tested
  obtain ⟨k,s⟩ := smaller (x.add y)
  obtain ⟨K,p,r⟩ := Germ.transfer
  refine ⟨_,k,constant_pos p d k,?_⟩
  intro L ne dim
  let m := (Nat.log 2 (levels L.card)+2)^k
  have pm : 1 ≤ m := one_le_pow₀ (by omega)
  have pd : 1 ≤ (levels L.card)^d := one_le_pow₀ (levels_pos _)
  obtain ⟨fd,fm,fi,c⟩ := r L ne dim _ (Nat.mul_pos pm pd)
    (g _ m fun h u => (Nat.le_add_right (f h) (l h)).trans (s _ _ u))
    (t _ m fun h u => (Nat.le_add_left (l h) (f h)).trans (s _ _ u))
  refine ⟨fd,fm,fi,?_⟩
  rw [← Nat.cast_add,← Nat.cast_add]
  simpa only [Nat.cast_pow] using convert_count (card_pos.mpr ne) c

end
end Voronoi.Repetition
