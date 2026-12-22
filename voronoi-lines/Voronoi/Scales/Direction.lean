import Voronoi.Scales.Profile

/-!
# Direction cells at a prescribed transverse unit
-/

namespace Voronoi.Scales

open Finset Exponent Exponent.Count Exponent.Spatial Anchors
open scoped Classical
noncomputable section

variable {α ι : Type} {a : ℝ → ℝ} {K L B C D E R r s t u v b c d h k w δ ε η θ τ : ℝ}
variable {X Y Z U V N Q O : R3} {A : Finset R3} {g : Grid A} {l m n i j : ℕ}

structure Frame (K : ℝ) (A : Finset R3) where
  a : ℝ → ℝ
  law : Full K a
  grid : Grid A
  unit : ∀ u ∈ A, ‖u‖ = 1

namespace Frame
variable (f : Frame K A)

theorem large (t : ℝ) : ∃ i, 1024*f.a t ≤ f.grid.scale i := by
  obtain ⟨i,r,_⟩ := Breadth.stop f.grid (1024*f.a t)
  exact ⟨i+1,by rw [f.grid.step]; exact r⟩

def level (t : ℝ) := Nat.find (f.large t)

theorem lower (t : ℝ) : 1024*f.a t ≤ f.grid.scale (f.level t) :=
  Nat.find_spec (f.large t)

theorem upper (t : ℝ) : f.level t = 0 ∨ f.grid.scale (f.level t) ≤ 16384*f.a t := by
  rcases Nat.eq_zero_or_pos (f.level t) with e|e
  · exact .inl e
  obtain ⟨i,r⟩ := Nat.exists_eq_succ_of_ne_zero e.ne'
  have h : ¬1024*f.a t ≤ f.grid.scale i := Nat.find_min (f.large t)
    (show i < f.level t by omega)
  right
  rw [r,f.grid.step]
  linarith only [h]

theorem grow (p : 0 < t) (h : t ≤ s) : f.level t ≤ f.level s :=
  Nat.find_min' (f.large t) ((mul_le_mul_of_nonneg_left (f.law.mono p h) (by norm_num)).trans
    (f.lower _))

def axis (t : ℝ) (x : R3) := f.grid.point (f.level t) x

theorem norm (t : ℝ) (x : X ∈ A) : ‖f.axis t X‖ = 1 :=
  f.unit _ (f.grid.sub _ _ x)

theorem near (p : 0 < t) (x : X ∈ A) : ‖f.axis t X-X‖ ≤ 32768*f.a t := by
  rcases f.upper t with h|h
  · rw [axis,h,f.grid.first,sub_self,norm_zero]
    exact mul_nonneg (by norm_num) (f.law.pos p).le
  rw [axis,← dist_eq_norm]
  linarith only [f.grid.near (f.level t) _ x,h]

theorem apart (t : ℝ) (x : X ∈ A) (y : Y ∈ A) (h : f.axis t X ≠ f.axis t Y) :
    1024*f.a t ≤ dist (f.axis t X) (f.axis t Y) :=
  (f.lower _).trans (f.grid.apart _ _ x _ y h)

theorem coarser (p : 0 < t) (h : t ≤ s) (e : f.axis t X = f.axis t Y) :
    f.axis s X = f.axis s Y :=
  f.grid.coarser (f.grow p h) e

theorem padded {T : Finset R3} (p : f.grid.Padded T (8*f.a t))
    (x : X ∈ T) (y : Y ∈ T) : f.axis t X = f.axis t Y := by
  obtain ⟨v,h,r⟩ := p
  apply f.grid.coarser _ (r _ x _ y)
  by_contra! e
  have z := f.grid.grow (show f.level t + 1 ≤ v from e)
  rw [f.grid.step] at z
  linarith only [h,z,f.lower t,f.grid.pos (f.level t)]

theorem separate (x : X ∈ A) (y : Y ∈ A) (e : ∀ t > 0, f.axis t X = f.axis t Y) :
    X = Y := by
  by_contra h
  have p := dist_pos.mpr h
  obtain ⟨t,u,v⟩ := f.law.low (dist X Y/100000) (by positivity)
  have a := f.near u x
  have b := f.near u y
  rw [e t u,← dist_eq_norm] at a
  rw [← dist_eq_norm] at b
  linarith only [a,b,v,p,dist_triangle_left X Y (f.axis t Y)]

theorem top : ∃ t > 0, ∀ x ∈ A, ∀ y ∈ A, f.axis t x = f.axis t y := by
  obtain ⟨i,h⟩ := f.grid.root
  obtain ⟨t,u,v⟩ := f.law.high _ (f.grid.pos i)
  refine ⟨t,u,fun x a y b => f.grid.coarser ?_ (h x a y b)⟩
  by_contra! e
  linarith only [f.grid.grow e.le,f.grid.pos i,v,f.lower t]

end Frame

end
end Voronoi.Scales
