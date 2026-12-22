import Voronoi.Scales.Metric

/-!
# Recovering an upper bound from an axial and a transverse displacement
-/

namespace Voronoi.Scales

open Finset Exponent Exponent.Count Exponent.Spatial Anchors
open scoped Classical
noncomputable section

variable {α ι : Type} {a : ℝ → ℝ} {K L B C D E R r s t u v b c d h k w δ ε η θ τ : ℝ}
variable {X Y Z U V N Q O : R3} {A : Finset R3} {g : Grid A} {l m n i j : ℕ}
variable {f : Frame K A}

namespace Point
variable {x y z : Point f}

theorem spread (pt : 0 < t) (e : x.axis t = y.axis t)
    (u : ‖x.q-y.q‖ ≤ d*f.a t) (v : ‖Height.h x.dir (x.q-y.q)‖ ≤ d*(f.a t*f.a t))
    (p : ‖x.N-y.N‖ ≤ d) :
    dist x y ≤ max t (32769*d) := by
  apply le
  intro s ps
  rcases le_total s t with r|r
  · exact (bound s ..).trans (r.trans (le_max_left ..))
  apply le_max_of_le_right
  have w := f.law.mono pt r
  have a := (norm_nonneg _).trans p
  have q := u.trans (mul_le_mul_of_nonneg_left w a)
  have z := v.trans (mul_le_mul_of_nonneg_left (mul_self_le_mul_self (f.law.pos pt).le w) a)
  have b := f.law.pos ps
  refine write ps (f.coarser pt r e) ?_ ?_ ?_
  · exact q.trans (mul_le_mul_of_nonneg_right (by linarith only [a]) b.le)
  · linarith only [Bundle.projection (x.norm s) x.unit (x.q-y.q),z,
      mul_le_mul (x.near ps) q (norm_nonneg _) (by positivity)]
  linarith only [p,a]

theorem same (pt : 0 < t) (e : x.dir = y.dir)
    (u : ‖x.q-y.q‖ ≤ d*f.a t) (v : Height.h x.dir (x.q-y.q) = 0)
    (p : ‖x.N-y.N‖ ≤ d) : dist x y ≤ max t (32769*d) :=
  spread pt (by unfold axis; rw [e]) u
    (by rw [v,norm_zero]; exact mul_nonneg ((norm_nonneg _).trans p) (mul_self_nonneg _)) p

theorem reverse (pt : 0 < t) (ps : 0 < s) (e : x.axis t = y.axis t)
    (b : 1 ≤ B) (h : f.a s ≤ B*f.a t)
    (w : dist (coords (x.axis s) (f.a s) x) (coords (x.axis s) (f.a s) y) ≤ d) :
    dist x y ≤ max t (32769*(32769*d*(B*B))) := by
  obtain ⟨l,r,n⟩ := (coords_le (f.law.pos ps)).mp w
  have a := (norm_nonneg _).trans n
  have b₂ : B ≤ B*B := le_mul_of_one_le_right (by linarith) b
  have d₀ : d ≤ 32769*d := by linarith
  have d₁ : d ≤ 32769*d*(B*B) :=
    d₀.trans (le_mul_of_one_le_right (a.trans d₀) (b.trans b₂))
  refine spread pt e ?_ ?_ (n.trans d₁)
  · refine (l.trans (mul_le_mul_of_nonneg_left h a)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul d₀ b₂ (by linarith) (a.trans d₀))
      (f.law.pos pt).le
  have u := x.near ps
  rw [norm_sub_rev] at u
  have v := f.law.pos ps
  have p : ‖Height.h x.dir (x.q-y.q)‖ ≤ 32769*d*(f.a s*f.a s) := by
    linarith only [Bundle.projection x.unit (x.norm s) (x.q-y.q),r,
      mul_le_mul u l (norm_nonneg _) (by positivity)]
  refine p.trans ((mul_le_mul_of_nonneg_left (mul_self_le_mul_self v.le h)
    (show 0 ≤ 32769*d by positivity)).trans_eq ?_)
  ring

end Point

end
end Voronoi.Scales
