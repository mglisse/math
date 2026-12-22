import Voronoi.Scales.Direction

/-!
# The three coordinates at one scale
-/

namespace Voronoi.Scales

open Finset Exponent Exponent.Count Exponent.Spatial Anchors
open scoped Classical
noncomputable section

variable {α ι : Type} {a : ℝ → ℝ} {K L B C D E R r s t u v b c d h k w δ ε η θ τ : ℝ}
variable {X Y Z U V N Q O : R3} {A : Finset R3} {g : Grid A} {l m n i j : ℕ}
variable {f : Frame K A}

/-- The last component holds an inward normal multiplied by the
lower endpoint of the current band of radii. -/
@[ext] structure Point {K : ℝ} {A : Finset R3} (f : Frame K A) where
  dir : R3
  mem : dir ∈ A
  q : R3
  N : R3

namespace Point
variable {x y z : Point f}

theorem unit (x : Point f) : ‖x.dir‖ = 1 := f.unit _ x.mem

def axis (x : Point f) (t : ℝ) := f.axis t x.dir

theorem norm (x : Point f) (t : ℝ) : ‖x.axis t‖ = 1 := f.norm t x.mem

theorem near (x : Point f) (p : 0 < t) : ‖x.axis t-x.dir‖ ≤ 32768*f.a t :=
  f.near p x.mem

theorem drift (x : Point f) (u : 0 < t) (v : 0 < s) :
    ‖x.axis t-x.axis s‖ ≤ 32768*(f.a t+f.a s) := by
  have b := x.near v
  rw [norm_sub_rev] at b
  linarith only [x.near u,b,norm_sub_le_norm_sub_add_norm_sub (x.axis t) x.dir (x.axis s)]

abbrev Model := R3 × R3 × R3

def coords (e : R3) (b : ℝ) (x : Point f) : Model :=
  (b⁻¹ • x.q,(b*b)⁻¹ • Height.h e x.q,x.N)

theorem coords_le (pb : 0 < b) :
    dist (coords U b x) (coords U b y) ≤ d ↔
      ‖x.q-y.q‖ ≤ d*b ∧ ‖Height.h U (x.q-y.q)‖ ≤ d*(b*b) ∧ ‖x.N-y.N‖ ≤ d := by
  simp only [coords,Prod.dist_eq]
  simp only [dist_eq_norm,← smul_sub,← map_sub,norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr pb.le), Real.norm_of_nonneg
      (inv_nonneg.mpr (mul_pos pb pb).le),max_le_iff,inv_mul_le_iff₀ pb,
      inv_mul_le_iff₀ (mul_pos pb pb)]
  rw [mul_comm d b,mul_comm d (b*b)]

def atLevel (t : ℝ) (x y : Point f) :=
  if x.axis t = y.axis t then
    min t (dist (coords (x.axis t) (f.a t) x) (coords (x.axis t) (f.a t) y))
  else t

theorem bound (t : ℝ) (x y : Point f) : atLevel t x y ≤ t := by
  unfold atLevel
  split
  · exact min_le_left ..
  exact le_rfl

theorem nonnegative (pt : 0 < t) (x y : Point f) : 0 ≤ atLevel t x y := by
  unfold atLevel
  split
  · exact le_min pt.le dist_nonneg
  exact pt.le

theorem read (pt : 0 < t) (h : atLevel t x y ≤ d) (lt : d < t) :
    x.axis t = y.axis t ∧ ‖x.q-y.q‖ ≤ d*f.a t ∧
      ‖Height.h (x.axis t) (x.q-y.q)‖ ≤ d*(f.a t*f.a t) ∧ ‖x.N-y.N‖ ≤ d := by
  unfold atLevel at h
  split at h
  next e =>
    exact ⟨e,(coords_le (f.law.pos pt)).mp ((min_le_iff.mp h).resolve_left lt.not_ge)⟩
  exact (lt.not_ge h).elim

theorem write (pt : 0 < t) (e : x.axis t = y.axis t) (l : ‖x.q-y.q‖ ≤ d*f.a t)
    (w : ‖Height.h (x.axis t) (x.q-y.q)‖ ≤ d*(f.a t*f.a t)) (n : ‖x.N-y.N‖ ≤ d) :
    atLevel t x y ≤ d := by
  rw [atLevel,if_pos e]
  exact (min_le_right ..).trans ((coords_le (f.law.pos pt)).mpr ⟨l,w,n⟩)

end Point

end
end Voronoi.Scales
