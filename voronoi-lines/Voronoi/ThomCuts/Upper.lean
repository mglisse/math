import Voronoi.RealAlgebra.Paths

/-!
# A total convention for suprema
-/

namespace Voronoi.ThomCuts

open Finset RealAlgebra RealAlgebra.Context Polynomial
open scoped Classical
noncomputable section

variable {A B W R : Type*} [CommRing R] {D : Context B W R}
variable {t x y : B → W → ℝ} {S : Set ℝ} {u z : ℝ} {m n : ℕ}

def valid (S : Set ℝ) := S.Nonempty ∧ BddAbove S

def tip (S : Set ℝ) : ℝ := if valid S then sSup S else 0

def ceilingOf (S : Set ℝ) (u : ℝ) := ∀ z, z ∈ S → z ≤ u

def endsAt (S : Set ℝ) (u : ℝ) :=
  (valid S → ceilingOf S u ∧ ∀ z, ceilingOf S z → u ≤ z) ∧ (¬valid S → u = 0)

theorem graph : endsAt S u ↔ u = tip S := by
  by_cases a : valid S
  · rw [tip,if_pos a]
    have b := isLUB_csSup a.1 a.2
    exact ⟨fun h => IsLUB.unique ⟨fun _ => (h.1 a).1 _,fun _ => (h.1 a).2 _⟩ b,
      fun h => by subst u; exact ⟨fun _ => ⟨fun _ p => b.1 p,fun _ p => b.2 (fun _ => p _)⟩,fun l => (l a).elim⟩⟩
  rw [tip,if_neg a]
  exact ⟨fun h => h.2 a,fun h => ⟨fun w => (a w).elim,fun _ => h⟩⟩

theorem between (p : z ∈ S) (b : ∀ x ∈ S, x ≤ u) : z ≤ tip S ∧ tip S ≤ u := by
  have v : valid S := ⟨⟨_,p⟩,⟨u,fun _ => b _⟩⟩
  rw [tip,if_pos v]
  exact ⟨le_csSup v.2 p,csSup_le v.1 b⟩

end
end Voronoi.ThomCuts
