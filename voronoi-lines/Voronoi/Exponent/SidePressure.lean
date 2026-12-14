import Voronoi.Exponent.Visit

/-!
# Support inequalities at allowed winners, equation (37)

The positions used here include points selected by a semialgebraic
predicate, at which none of the other input labels have to be tested.
-/

namespace Voronoi.Exponent.NearFoot

open Set Finset Count Height Nearest Local
open scoped Classical

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {S : Sample E} {N X Y T O : E} {i j o : Finset S.label} {x y : S.label}
variable {α θ η κ ζ δ ρ ξ d t ω τ ε K : ℝ} {q n b l D : ℕ}
variable {u : Node S N} {G : TestGraph S q} {A : Annuli n κ}
variable {s : Scale E} {f g : Frame E}

namespace Visit

variable (a : Visit G u A d ρ ζ) (p : a.Valid)
variable (cap : a.Small) {e r : G.edge}
include a

theorem error_pos (j : G.J) : 0 < a.error j := by
  have p := a.scale_pos j
  have b := a.pos
  unfold error
  positivity

theorem error_bound (j : G.J) : a.scale j*a.error j ≤ 120000000*ρ := by
  have pj := a.scale_pos j
  rw [error,← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith only [mul_pos pj a.pos]

theorem left_win (v : a.Allowed e X) (i : G.I) :
    (G.A i).score X ≤ (G.B (G.m e)).score X :=
  (weak_of_strict (F:=fun j => (G.A j).score X) v.2.left i).trans_eq v.2.tie

theorem right_win (v : a.Allowed e X) (j : G.J) :
    (G.B j).score X ≤ (G.A (G.l e)).score X :=
  (weak_of_strict (F:=fun i => (G.B i).score X) v.2.right j).trans_eq v.2.tie.symm

include p

theorem compare (x : a.Allowed e X) (y : a.Allowed r Y) :
    Bounds (h N (Y-X)) (a.L (G.m e)) (a.L (G.m r))
      (z N (Y-X)) (a.error (G.m e)) (a.error (G.m r)) :=
  Height.sandwich p.unit (a.left_win x (G.l r)) (a.right_win y (G.m e))
    (a.left_win y (G.l e)) (a.right_win x (G.m r))
    (p.chord x.1 y.1 _ _) (p.chord y.1 x.1 _ _)

theorem speed (j) : ‖a.L j‖+a.error j ≤ 1201/d := by
  rw [le_div_iff₀ a.pd]
  have z := mul_le_mul_of_nonneg_right (a.scale_min j)
    (add_nonneg (norm_nonneg (a.L j)) (a.error_pos j).le)
  linarith only [z,p.upper j,a.error_bound j,a.tiny]

theorem lipschitz (x : a.Allowed e X) (y : a.Allowed r Y) :
    |z N (Y-X)| ≤ 1201/d*‖h N (Y-X)‖ :=
  (a.compare p x y).lipschitz (a.speed p _) (a.speed p _)

theorem equal (x : a.Allowed e X) (y : a.Allowed r Y) (eq : h N Y = h N X) :
    Y = X := by
  have w := a.lipschitz p x y
  have small : h N (Y-X) = 0 := by rw [map_sub,eq,sub_self]
  rw [small,norm_zero,mul_zero,abs_nonpos_iff] at w
  apply sub_eq_zero.mp
  rw [← Height.split N (Y-X),w,small,zero_smul,add_zero]

theorem near_plane {L : E} (x : a.Allowed e X) (y : a.Allowed r Y)
    (l : ‖a.L (G.m e)-L‖+a.error (G.m e) ≤ ω/s.D)
    (h : ‖a.L (G.m r)-L‖+a.error (G.m r) ≤ ω/s.D) :
    |z N (Y-X)-inner ℝ (Height.h N (Y-X)) L| ≤ ω/s.D*‖Height.h N (Y-X)‖ :=
  (a.compare p x y).near_plane l h

include cap

theorem separated {j k : G.J} (diff : 10000000*a.scale j ≤ a.scale k) :
    a.L j ≠ a.L k ∧ 8*(a.error j+a.error k) ≤ ‖a.L j-a.L k‖ := by
  have pj := a.scale_pos j
  have sep : 2*1200*a.scale j ≤ 1/400*a.scale k := by linarith only [diff,pj]
  have lower := wide_ratio pj (a.scale_pos k) sep (cap.lower j) (p.upper k)
  constructor
  · intro eq
    rw [eq,sub_self,norm_zero,mul_zero] at lower
    norm_num at lower
  · apply (mul_le_mul_iff_right₀ pj).mp
    have order : a.scale j ≤ a.scale k := by linarith only [diff,pj]
    linarith only [lower,a.error_bound j,a.error_bound k,a.tiny,
      mul_le_mul_of_nonneg_right order (a.error_pos k).le]

end Visit

namespace Batch

variable (a : Batch G u A d ρ ζ)
include a

theorem error_pos (j : G.J) : 0 < a.error j := a.visit.error_pos j

theorem error_bound (j : G.J) : a.scale j*a.error j ≤ 120000000*ρ := a.visit.error_bound j

theorem near_plane (p : Prepared S N α θ o) {e r : G.edge} {L : E}
    (x : a.Allowed e X) (y : a.Allowed r Y)
    (l : ‖a.L (G.m e)-L‖+a.error (G.m e) ≤ ω/s.D)
    (h : ‖a.L (G.m r)-L‖+a.error (G.m r) ≤ ω/s.D) :
    |z N (Y-X)-inner ℝ (Height.h N (Y-X)) L| ≤ ω/s.D*‖Height.h N (Y-X)‖ :=
  a.visit.near_plane (a.valid p) (e:=e) (r:=r) (s:=s) x y l h

end Batch
end Voronoi.Exponent.NearFoot
