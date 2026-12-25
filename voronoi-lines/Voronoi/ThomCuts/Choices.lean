import Voronoi.ThomCuts.Comparison

/-!
# A finite family of separators for arbitrary subsets of semialgebraic fibers
-/

namespace Voronoi.ThomCuts

open Finset RealAlgebra RealAlgebra.Context Polynomial
open scoped Classical
noncomputable section

variable {A B W R : Type*} [CommRing R] {D : Context B W R}
variable {t x y : B → W → ℝ} {S : Set ℝ} {u z : ℝ} {m n : ℕ}

/-- The selected cut need only work at the given height. All functions
in the family have comparison bounds, even at unselected heights. -/
structure Choices (P : A → ℝ → ℝ → Prop) (n m : ℕ) where
  cut : A → Fin n → ℝ → ℝ
  pick : ∀ a t (S : Set ℝ), (∀ x ∈ S, P a t x) →
    ∃ c, Separates (P a t) S (cut a c t)
  small : ∀ a b i j, Changes m (fun t => cut a i t ≤ cut b j t)

theorem choices (P : A → ℝ → ℝ → Prop)
    (test : (line A).next.formula (fun a w => P a w.1 w.2)) :
    ∃ n m : ℕ, 1 ≤ n ∧ Nonempty (Choices P n m) := by
  obtain ⟨U,keep⟩ := test
  let V := enrich U
  let e := Fintype.equivFin (Set (Index V))
  obtain ⟨m,c⟩ := compare_all V
  refine ⟨_,m,Fintype.card_pos (α:=Set (Index V)),⟨fun a i => boundary V a (e.symm i),?_,
    fun _ _ _ _ => c _ _ _ _⟩⟩
  intro a t S sub
  obtain ⟨J,g⟩ := separate U P (fun a t x y h => (keep a (t,x) (t,y) h).mp) a t S sub
  exact ⟨e J,by simpa only [e.symm_apply_apply] using g⟩

end
end Voronoi.ThomCuts
