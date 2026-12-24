import Voronoi.Lever.Stop

/-!
# Comparison from two regular gaps and the order on a third
-/

namespace Voronoi.Lever

open Exponent Exponent.Count Nearest ContactOrder Watch Bearing
open scoped Classical
noncomputable section

variable {u v w : Site R3} {X Y Z N T P O : R3}
variable {r s b U W B G D d h t R L K σ ξ α ε δ γ η ρ : ℝ}
variable {A E F : Sphere u}

open Arena

variable {χ : Option ℕ} {S : Sample R3 χ} {x y z : S.label}
variable {f : Frame R3} {n : ℕ} {l o : Fin n → ℝ} {a : Fin n}
variable {G : Fin n → S.label → ℝ}

theorem ordered {A : Sphere (S.L x)} (adv : Advice S f l o (origins S) G)
    (j : Long A (S.L y) ε d) (t : Aim f (l a) (o a) A.n α)
    (p : Framed f (l a) (S.L x)) (q : Framed f (l a) (S.L y))
    (r : Framed f (l a) (S.L z))
    (m : Regular f (l a) (o a) ((S.L y).u-(S.L x).u))
    (n : Regular f (l a) (o a) ((S.L z).u-(S.L x).u))
    (b : Regular f (l a) (o a) ((S.L z).u-(S.L y).u))
    (z₀ : signed ε G a y ≤ signed ε G a z) :
    Compare A (S.L y) (S.L z) ε α := by
  apply compare p q r t j m n
  have v := Bearing.order adv j.sign b q r (cone t) z₀
  unfold Watch.read
  linarith only [v,mul_nonneg t.pos.le (norm_nonneg ((S.L z).u-(S.L y).u))]

theorem test {x y z : Fin n} (w : Axial.Windows Departure.patternFormat l o)
    (u₀ : Framed f (l x) u)
    (e : Aim f (l x) (o x) E.n γ) (b : Aim f (l y) (o y) A.n α)
    (c : Aim f (l z) (o z) F.n δ)
    (i : x < y) (j : y < z) : Between E.n A.n F.n := by
  have g := Bearing.gap w i (cone e) (cone b)
  have h := Bearing.gap w j (cone b) (cone c)
  exact between (cone e) (cone b) (cone c) (by linarith only [g,e.pos])
    (by linarith only [h,b.pos]) u₀ E.orth A.orth F.orth

end
end Voronoi.Lever
