import Voronoi.ThomCuts.Upper

/-!
# Reading sign vectors after polynomial substitution
-/

namespace Voronoi.ThomCuts

open Finset RealAlgebra RealAlgebra.Context Polynomial
open scoped Classical
noncomputable section

variable {A B W R : Type*} [CommRing R] {D : Context B W R}
variable {t x y : B → W → ℝ} {S : Set ℝ} {u z : ℝ} {m n : ℕ}

variable {K : Type*} [CommRing K] {σ τ : K →+* ℝ} {U : Finset K}

theorem same_tag (p : Agrees U σ τ) : RealAlgebra.code U σ = RealAlgebra.code U τ := by
  unfold RealAlgebra.code
  congr 1
  funext k
  exact Prod.ext (decide_eq_decide.mpr (p k k.2).pos) (decide_eq_decide.mpr (p k k.2).neg)

theorem read_poly (g : B → W → K →+* ℝ) (p : ∀ a, D.scalar (fun b w => g b w a))
    (q : D.scalar x) (P : K[X]) : D.scalar (fun b w => up (g b w) (x b w) P) := by
  induction P using Polynomial.induction_on with
  | C a => simpa only [up_C] using p a
  | add f g l r => simpa only [map_add] using l.add r
  | monomial n a _ =>
    simpa only [map_mul,map_pow,up_X,up_C] using (p a).mul (q.pow (n+1))

theorem read_signs (g : B → W → K →+* ℝ) (U : Finset K)
    (p : ∀ a, D.scalar (fun b w => g b w a))
    (f : B → Fin (Fintype.card (U → Bool × Bool)) → Prop) :
    D.formula (fun b w => f b (RealAlgebra.code U (g b w))) := by
  unfold scalar at p
  choose r q using p
  refine ⟨U.image r,?_⟩
  intro b w v h
  dsimp only at q ⊢
  have a : Agrees U (g b w) (g b v) := by
    intro k s
    rw [← q k,← q k]
    exact h _ (mem_image_of_mem r s)
  rw [same_tag a]

end
end Voronoi.ThomCuts
