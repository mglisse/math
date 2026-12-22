import Voronoi.Scales.Spread
import Voronoi.Exponent.Mesh

/-!
# Euclidean coordinates for a ball in the contact metric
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

abbrev Space := R3 × Model

def code (o : Point f) (s r : ℝ) (x : Point f) : Space :=
  ((f.a (r/8))⁻¹ • (x.axis (r/8)-o.axis s),
    r⁻¹ • (coords (o.axis s) (f.a s) x-coords (o.axis s) (f.a s) o))

variable {o : Point f}

theorem size (pr : 0 < r) (ps : 0 < s) (h : B*r < s)
    (u : f.a s ≤ L*f.a (r/8)) (v : dist x o ≤ B*r) :
    ‖code o s r x‖ ≤ max (32768*(1+L)) B := by
  obtain ⟨e,l,w,n⟩ := observe ps v h
  have t := f.law.pos (show 0 < r/8 by positivity)
  have p := (coords_le (f.law.pos ps)).mpr ⟨l,w,n⟩
  rw [e] at p
  rw [code,Prod.norm_def]
  dsimp only
  apply max_le_max
  · rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_le_iff₀ t,← e]
    linarith only [u,x.drift (by positivity : 0 < r/8) ps]
  rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_le_iff₀ pr,← dist_eq_norm,mul_comm]
  exact p

theorem small (pr : 0 < r) (ps : 0 < s) (l : 1 ≤ L) (u : f.a s ≤ L*f.a (r/8))
    (p : 0 < δ) (k : δ ≤ 1) (tiny : 10000000000*δ*(L*L) ≤ 1)
    (e : x.axis s = o.axis s) (h : ‖code o s r x-code o s r y‖ ≤ δ) : dist x y ≤ r/8 := by
  have pt : 0 < r/8 := by positivity
  have w := f.law.pos pt
  rw [← dist_eq_norm] at h
  rw [code,code,Prod.dist_eq] at h
  simp only [Spatial.normalized _ w,Spatial.normalized _ pr,max_le_iff,
    div_le_iff₀ w,div_le_iff₀ pr] at h
  have a : x.axis (r/8) = y.axis (r/8) := by
    by_contra z
    have g : 1024*f.a (r/8) ≤ dist (x.axis (r/8)) (y.axis (r/8)) := f.apart (r/8) x.mem y.mem z
    linarith only [h.1,w,mul_le_mul_of_nonneg_right k w.le,g]
  rw [← e] at h
  apply (reverse pt ps a l u h.2).trans
  refine max_le le_rfl ?_
  linarith only [mul_le_mul_of_nonneg_right tiny pr.le,
    show 0 ≤ δ*r*L^2 by positivity]

end Point

end
end Voronoi.Scales
