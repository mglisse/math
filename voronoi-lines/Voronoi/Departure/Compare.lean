import Voronoi.Departure.Scalar

/-!
# The one-sided inequalities in both directions
-/

namespace Voronoi.Departure

open Exponent Axial
open scoped Classical
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {f : Frame E} {i j k l a b c d : Site E}
variable {u v w p q z X Y Z O P Q U V : E}
variable {x y s t r R D H J K L M A B C α β γ ε η θ τ σ δ ρ : ℝ}

namespace Pair

variable (h : Pair f i j Z t)
include h

theorem lower_bound (a : Local i j Z t r (travel i Z X)) (ray : Ray f i X t x r)
    (win : j.score X ≤ i.score X) :
    lower (view f t (offset i j Z)) (travel i Z X) (view f t (j.u-i.u)) r := by
  refine Scalar.left ray.pr h.pos (h.square a) (h.actual ray.narrow _) (h.diff a ray).1 ?_
  linarith only [ray.power j Z,win]

theorem upper_bound (a : Local i j Z t r (travel i Z X)) (ray : Ray f i X t x r)
    (win : i.score X ≤ j.score X) :
    upper (view f t (offset i j Z)) (travel i Z X) (view f t (j.u-i.u)) r := by
  refine Scalar.right ray.pr h.pos (h.actual ray.narrow _) (h.diff a ray).1 (h.diff a ray).2 ?_
  linarith only [ray.power j Z,win,sq_nonneg ‖apart i j Z (travel i Z X)‖]

theorem before (a : Local i j Z t r (travel i Z X)) (ray : Ray f i X t x r)
    (win : j.score X ≤ i.score X) :
    view f t (offset i j Z) ≤ 2*|travel i Z X| * view f t (j.u-i.u) :=
  Scalar.small ray.pr h.pos (h.lower_bound a ray win)

theorem after (a : Local i j Z t r (travel j Z X)) (ray : Ray f j X t x r)
    (win : i.score X ≤ j.score X) (neg : travel j Z X ≤ 0) :
    -travel j Z X * view f t (j.u-i.u) ≤ 2*view f t (offset i j Z) := by
  have v := ray.inequality Z win
  dsimp only at v
  rw [swap,inner_neg_left,norm_neg] at v
  exact Scalar.large h.pos (Scalar.back ray.pr (h.square a) (h.actual ray.narrow _) v) neg

theorem shift (a : Local i j Z t r (travel i Z X)) (ray : Ray f i X t x r)
    (win : j.score X ≤ i.score X) (bound : |view f t (offset i j Z)| ≤ K*view f t (j.u-i.u))
    (back : -M ≤ travel i Z X) (pm : 0 ≤ M) :
    |travel i Z X| + r*view f t (j.u-i.u) ≤ 100*(K+M) :=
  Scalar.travel ray.pr h.pos (h.lower_bound a ray win) bound back pm

theorem angle (a : Local i j Z t r (travel i Z X)) (ray : Ray f i X t x r)
    (tie : j.score X = i.score X) :
    |view f t (offset i j Z)| ≤
      10*(|travel i Z X|+r*view f t (j.u-i.u))*view f t (j.u-i.u) :=
  Scalar.tie ray.pr h.pos (h.lower_bound a ray tie.le) (h.upper_bound a ray tie.ge)

end Pair

end
end Voronoi.Departure
