import Voronoi.Mount.Outside

/-!
# One intermediate annulus separates the two geometric tests
-/

namespace Voronoi.Mount

open Finset Exponent Exponent.Count Nearest Budget Endpoint Timeline ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j : Finset S.label} {x y : S.label}
variable {b n k q L C h m D : ℕ} {R K ε s t d r δ η J : ℝ}
variable {H F : Finset (Edge S)} {e w z : Edge S} {a : Bool} {P : ListData S b K} {k' : Fin b}
variable {E : Type} [MetricSpace E] {u v : Time S}

namespace Base
variable (p : Base S E)

theorem divide (o : 1 ≤ K) (j : 1 ≤ J) (pack : Spatial.Packing E (2+1) n)
    (test : Overlay.Test S.M p.key m J C)
    (local_test : ∀ {i : ℕ} {F : Finset (Edge S)} {P : ListData (p.plan.block i) b K},
      P.Valid F L → Cheap F h) :
    Geometric p.place (pairs S) L (b+1+m) (max (h*(2*1)) (L*C*(2*(n*2)))) (16*max K J) := by
  intro H c A z
  have two : 2 ≤ 16*max K J := by linarith only [o,le_max_left K J]
  rcases Overlay.split A two p.R with ⟨f,low,hi⟩|⟨f,high⟩
  · have g := mul_le_mul_of_nonneg_left (le_max_left K J) (by norm_num : (0:ℝ) ≤ 16)
    have t := p.inside o (fun e l => p.shorten (z e l) f g) c low hi local_test
    exact fun x => (t x).trans (Nat.mul_le_mul_right _ (le_max_left ..))
  have g := mul_le_mul_of_nonneg_left (le_max_right K J) (by norm_num : (0:ℝ) ≤ 16)
  have t := p.outer j pack (fun e l => p.shorten (z e l) f g) c high test
  exact fun x => (t x).trans (Nat.mul_le_mul_right _ (le_max_right ..))

end Base

end
end Voronoi.Mount
