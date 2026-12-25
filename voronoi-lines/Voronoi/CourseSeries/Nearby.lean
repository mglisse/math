import Voronoi.CourseSeries.Start

/-!
# Transfer to the initial pairs of neighboring edges
-/

namespace Voronoi.CourseSeries

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies PlaneCopies Compression ContactOrder RaySteps RadialKeys AnchorRows CourseRows
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c M H R : ℝ} {i j l l' : Fin n} {t : Fin b ↪o Fin n}
variable {T : Table S Z n} {Y : Z → R3} {U N O P Q : R3} {σ : Bool → Bool}
variable {B η ε C μ δ ξ : ℝ} {I I' : Finset S.label} {r r' : S.label}
variable {w : Finset S.label → ℝ} {tag : Breadth.Keys S q} {j₀ : Fin q}
variable {val : Breadth.Value S} {φ : Breadth.Scale}

namespace Fixed
variable (p : Fixed T V E L w Y G H)
include p

theorem close_to (m : e ∈ E) (u : z ∈ E) (eq : V a e = V a z)
    (lt : l < i) (j) :
    4*H*‖contact T j z false-Y z‖ ≤ w (T.X i e) :=
  (mul_le_mul_of_nonneg_right p.margin (norm_nonneg _)).trans
    ((p.pin _ u j l).trans (p.prev m u eq lt))

theorem near_start (m : e ∈ E) (u : z ∈ E) (eq : V a e = V a z)
    (lt : l < i) (j o) :
    H*dist (contact T j e false) (contact T l z o) ≤ w (T.X i e) := by
  let P := contact T j e false
  let Q := contact T l z false
  let B := contact T l z o
  have v := norm_sub_le_norm_sub_add_norm_sub P (Y e) B
  have g := norm_sub_le_norm_sub_add_norm_sub (Y e) (Y z) B
  have t := norm_sub_le_norm_sub_add_norm_sub (Y z) Q B
  rw [norm_sub_rev (Y z) Q] at t
  have r : 4*H*‖P-Y e‖ ≤ w (T.X i e) := p.close_to m m (a:=false) rfl lt j
  have s : 4*H*‖Q-Y z‖ ≤ w (T.X i e) := p.close_to m u eq lt l
  have c := (mul_le_mul_of_nonneg_right p.margin (norm_nonneg _)).trans (p.close _ _ m _ u eq i)
  have f : 4*H*‖Q-B‖ ≤ w (T.X i e) :=
    (mul_le_mul_of_nonneg_left (p.chord u l o) (by linarith only [p.highH] : 0 ≤ 4*H)).trans
      ((mul_le_mul p.margin (p.high _ (p.outer _ u l).mem)
        (S.positive_d _ (p.outer _ u l).mem).le p.pg.le).trans (p.later _ _ u _ m eq.symm _ _ lt))
  rw [dist_eq_norm]
  change H*‖P-B‖ ≤ _
  linarith only [r,s,c,f,mul_le_mul_of_nonneg_left v p.ph.le,
    mul_le_mul_of_nonneg_left g p.ph.le,mul_le_mul_of_nonneg_left t p.ph.le]

theorem other (m : e ∈ E) (u : z ∈ E) (eq : V a e = V a z)
    (lt : l < i) (j) :
    H*dist (contact T j z false) (contact T l z false) ≤ w (T.X i e) := by
  have v := dist_triangle_right (contact T j z false) (contact T l z false) (Y z)
  simp only [dist_eq_norm] at v ⊢
  linarith only [p.close_to m u eq lt j,p.close_to m u eq lt l,
    mul_le_mul_of_nonneg_left v p.ph.le,p.pos m i]

theorem nearby (f : Fin m → Fin n) (lt : ∀ i, l < f i) :
    CourseRows.Nearby (SmallTurns.traced T l f) V E L w H :=
  ⟨⟨p.copies,fun _ m => p.outer _ m l,fun _ m i => p.outer _ m (f i)⟩,p.ph,
    fun _ _ m _ u eq i j => p.near_start m u eq (lt j) (f i),
    fun _ _ m _ u eq i j => p.other m u eq (lt i) (f j),
    fun _ _ m _ u eq i => p.small m u eq (lt i)⟩

end Fixed

end
end Voronoi.CourseSeries
