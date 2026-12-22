import Voronoi.Scales.Bounded

/-!
# A distance at all scales on contact data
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

def rho (x y : Point f) := ⨆ t, levels x y t

theorem rho_le (h : ∀ t > 0, atLevel t x y ≤ d) : rho x y ≤ d := by
  letI : Nonempty (Set.Ioi (0 : ℝ)) := ⟨⟨1,show (0:ℝ) < 1 from zero_lt_one⟩⟩
  exact ciSup_le fun t => h t t.2

theorem lower (pt : 0 < t) (x y : Point f) : atLevel t x y ≤ rho x y :=
  le_ciSup (bounded x y) ⟨t,pt⟩

theorem zero (e : rho x y = 0) : x = y := by
  have g (t) (p : 0 < t) := read p ((lower p x y).trans_eq e) p
  obtain ⟨_,u,_,v⟩ := g 1 zero_lt_one
  rw [zero_mul] at u
  exact Point.ext (f.separate x.mem y.mem (fun t p => (g _ p).1))
    (sub_eq_zero.mp (norm_le_zero_iff.mp u)) (sub_eq_zero.mp (norm_le_zero_iff.mp v))

instance : MetricSpace (Point f) where
  dist := rho
  dist_self x := le_antisymm (rho_le (fun _ p => (self p x).le))
    ((self zero_lt_one x).ge.trans (lower zero_lt_one _ _))
  dist_comm x y := congrArg iSup (funext fun t => symm t.val x y)
  dist_triangle x y z := rho_le fun _ p =>
    (triangle p x y z).trans (add_le_add (lower p ..) (lower p ..))
  eq_of_dist_eq_zero := zero

theorem le (h : ∀ t > 0, atLevel t x y ≤ d) : dist x y ≤ d := rho_le h

theorem observe (pt : 0 < t) (h : dist x y ≤ d) (lt : d < t) :
    x.axis t = y.axis t ∧ ‖x.q-y.q‖ ≤ d*f.a t ∧
      ‖Height.h (x.axis t) (x.q-y.q)‖ ≤ d*(f.a t*f.a t) ∧ ‖x.N-y.N‖ ≤ d :=
  read pt ((lower pt x y).trans h) lt

theorem close (pt : 0 < t) (h : dist x y ≤ d) (lt : d < t) :
    ‖x.dir-y.dir‖ ≤ 65536*f.a t ∧ ‖x.q-y.q‖ ≤ d*f.a t ∧
      ‖Height.h x.dir (x.q-y.q)‖ ≤ 32769*d*(f.a t*f.a t) ∧ ‖x.N-y.N‖ ≤ d := by
  obtain ⟨e,w,z,k⟩ := observe pt h lt
  have r := x.near pt
  rw [norm_sub_rev] at r
  refine ⟨?_,w,?_,k⟩
  · rw [e] at r
    linarith only [norm_sub_le_norm_sub_add_norm_sub x.dir (y.axis t) y.dir,r,y.near pt]
  linarith only [Bundle.projection x.unit (x.norm t) (x.q-y.q),z,
    mul_le_mul r w (norm_nonneg _) (by have := f.law.pos pt; positivity)]

end Point

end
end Voronoi.Scales
