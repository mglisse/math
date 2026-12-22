import Voronoi.Scales.Window

/-!
# The one-level distances form a bounded family of pseudometrics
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

theorem self (pt : 0 < t) (x : Point f) : atLevel t x x = 0 := by
  rw [atLevel,if_pos rfl,dist_self,min_eq_right pt.le]

theorem symm (t : ℝ) (x y : Point f) : atLevel t x y = atLevel t y x := by
  by_cases e : x.axis t = y.axis t
  · rw [atLevel,atLevel,if_pos e,if_pos e.symm,e,dist_comm]
  rw [atLevel,atLevel,if_neg e,if_neg (Ne.symm e)]

theorem triangle (pt : 0 < t) (x y z : Point f) :
    atLevel t x z ≤ atLevel t x y + atLevel t y z := by
  by_cases h : atLevel t x y + atLevel t y z < t
  case neg => exact (bound _ _ _).trans (not_lt.mp h)
  have l := nonnegative pt x y
  have r := nonnegative pt y z
  have a : atLevel t x y < t := by linarith
  have b : atLevel t y z < t := by linarith
  have u := (read pt le_rfl a).1
  have v := (read pt le_rfl b).1
  rw [atLevel,if_pos u,min_lt_iff] at a
  rw [atLevel,if_pos v,min_lt_iff] at b
  rw [atLevel,atLevel,atLevel,if_pos u,if_pos v,if_pos (u.trans v),
    min_eq_right ((a.resolve_left (lt_irrefl _)).le),
    min_eq_right ((b.resolve_left (lt_irrefl _)).le),u]
  exact (min_le_right ..).trans (dist_triangle ..)

theorem eventually (pt : 0 < t) (e : x.axis t = y.axis t) (h : t ≤ s)
    (u : ‖x.q-y.q‖ ≤ d*f.a t) (v : ‖x.q-y.q‖ ≤ d*(f.a t*f.a t))
    (p : ‖x.N-y.N‖ ≤ d) : atLevel s x y ≤ d := by
  have w := f.law.mono pt h
  have a := (norm_nonneg _).trans p
  refine write (pt.trans_le h) (f.coarser pt h e)
    (u.trans (mul_le_mul_of_nonneg_left w a)) ?_ p
  exact (Height.h_bound (x.norm s) _).trans (v.trans (mul_le_mul_of_nonneg_left
    (mul_self_le_mul_self (f.law.pos pt).le w) a))

def levels (x y : Point f) (t : Set.Ioi (0 : ℝ)) := atLevel t.val x y

theorem bounded (x y : Point f) : BddAbove (Set.range (levels x y)) := by
  obtain ⟨t,pt,h⟩ := f.top
  have p := f.law.pos pt
  let d := max (max t ‖x.N-y.N‖)
    (max (‖x.q-y.q‖/f.a t) (‖x.q-y.q‖/(f.a t*f.a t)))
  refine ⟨d,?_⟩
  rintro _ ⟨⟨s,_⟩,rfl⟩
  rcases le_total s t with e|e
  · exact (bound s x y).trans (e.trans (le_max_of_le_left (le_max_left ..)))
  exact eventually pt (h _ x.mem _ y.mem) e ((div_le_iff₀ p).mp
    (le_max_of_le_right (le_max_left ..))) ((div_le_iff₀ (mul_pos p p)).mp
      (le_max_of_le_right (le_max_right ..))) (le_max_of_le_left (le_max_right ..))

end Point

end
end Voronoi.Scales
