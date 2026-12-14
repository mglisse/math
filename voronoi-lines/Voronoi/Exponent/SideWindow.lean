import Voronoi.Exponent.ReferenceFoot

/-!
# Foot control on all the allowed positions in Section 8.4
-/

namespace Voronoi.Exponent.NearFoot

open Set Finset Count Height Nearest Local
open scoped Classical

variable {χ : Option ℕ}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {S : Sample E χ} {N X Y T O : E} {i j o : Finset S.label} {x y : S.label}
variable {α θ η κ ζ δ ρ ξ d t ω τ ε K : ℝ} {q n b l D : ℕ}
variable {u : Node S N} {G : TestGraph S q} {A : Annuli n κ}
variable {s : Scale E} {f g : Frame E}

namespace Batch

variable (a : Batch G u A d ρ ζ) (p : Prepared S N α θ o)
variable (cap : θ ≤ 1/100000) {e r : G.edge}
include a

theorem window_diff (x : a.Window X) (y : a.Window Y) :
    ‖h N (Y-X)‖ ≤ 2*ρ*d ∧ |z N (Y-X)| ≤ 2*ρ := by
  rw [map_sub,map_sub,← sub_sub_sub_cancel_right _ _ u.O,
    ← sub_sub_sub_cancel_right (z N Y) _ a.z0]
  exact ⟨(norm_sub_le _ _).trans (by linarith only [x.1,y.1]),
    (abs_sub _ _).trans (by linarith only [x.2,y.2])⟩

theorem cost_small (i : G.I) : |z N (G.A i).u| ≤ d := by
  have t : |z N (G.A i).u| ≤ ρ*d :=
    (le_add_of_nonneg_left (norm_nonneg _)).trans ((u.ord _).trans (a.left i))
  exact t.trans (mul_le_of_le_one_left a.pd.le (by linarith only [a.loose]))

theorem cost_large (j : G.J) : |z N (G.B j).u| ≤ a.scale j :=
  (le_add_of_nonneg_left (norm_nonneg _)).trans (u.ord _)

include p

theorem small_at_root (i : G.I) :
    ‖(G.A i).foot (S.X a.root)‖ ≤ 6*(ρ*d) ∧
    |z N ((G.A i).foot (S.X a.root))| ≤ 35*(ρ*d)^2 :=
  p.cost_foot (a.seen i) (a.initial a.base).mem (a.left _)
    ((a.early a.base).2.trans (mul_le_mul_of_nonneg_right a.le a.pd.le))

theorem small_at (x : a.Window X) (i : G.I) :
    ‖h N ((G.A i).foot X)‖ ≤ 40*ρ*d ∧ |z N ((G.A i).foot X)| ≤ 40*ρ*d^2 := by
  obtain ⟨w,z⟩ := a.window_diff (a.window p (a.early _)) x
  obtain ⟨b,t⟩ := Height.shift p.unit (a.cost_small i) w z
  obtain ⟨l,r⟩ := a.small_at_root p i
  have norm := (h_bound p.unit _).trans l
  have bnd := norm_le_norm_sub_add (h N ((G.A i).foot X)) (h N ((G.A i).foot (S.X a.root)))
  constructor
  · linarith only [b,norm,bnd,mul_pos a.pos a.pd]
  · have e := abs_add_le (Height.z N ((G.A i).foot X)-Height.z N ((G.A i).foot (S.X a.root)))
      (Height.z N ((G.A i).foot (S.X a.root)))
    rw [sub_add_cancel] at e
    have pr := mul_pos a.pos (sq_pos_of_pos a.pd)
    linarith only [t,r,e,pr,mul_le_mul_of_nonneg_right a.loose pr.le]

theorem large_at (x : a.Window X) (j : G.J) :
    ‖h N ((G.B j).foot X)-h N (a.ref j)‖ ≤ 4*ρ*a.scale j ∧
    |z N ((G.B j).foot X)-z N (a.ref j)| ≤ 4*ρ*(a.scale j)^2 := by
  obtain ⟨w,z⟩ := a.window_diff (a.window p (a.early (a.edge j))) x
  have b := w.trans (mul_le_mul_of_nonneg_left (a.scale_min j)
    (show 0 ≤ 2*ρ from mul_nonneg (by norm_num) a.pos.le))
  have ch := Height.shift p.unit (a.cost_large j) b z
  rw [← mul_assoc (2:ℝ) 2 ρ,show (2:ℝ)*2 = 4 by norm_num] at ch
  exact ch

/-- Error measured per unit of horizontal displacement at the larger label. -/
noncomputable def error (j : G.J) := (3*(40*ρ)*(1+6/(1/400)))/((1/400)*a.scale j)

theorem chord (x : a.Window X) (y : a.Window Y) (i : G.I) (j : G.J) :
    Approx N ((G.B j).foot X-(G.A i).foot Y) (a.L j) (a.error j) := by
  have b := a.scale_pos j
  have r := a.pos
  have small := a.small_at p y i
  have large := a.large_at p x j
  refine approximate_chord b (by norm_num : (0:ℝ) < 1/400) (by positivity : 0 ≤ 40*ρ)
    (by linarith only [a.tiny]) ?_ ((h_bound p.unit _).trans (a.upper p j).1)
    ?_ ?_ ?_ ?_
  · linarith only [a.altitude p j]
  · linarith only [large.1,mul_pos r b]
  · linarith only [large.2,mul_pos r (sq_pos_of_pos b)]
  · exact small.1.trans (mul_le_mul_of_nonneg_left (a.scale_min j) (by positivity))
  · exact small.2.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ a.pd.le (a.scale_min j) 2) (by positivity))

end Batch

namespace Batch
variable {S : Sample E} {u : Node S N} {G : TestGraph S q} {o : Finset S.label}
variable (a : Batch G u A d ρ ζ) (p : Prepared S N α θ o)
include a p

theorem root_win : a.Allowed a.base (S.X a.root) := a.allowed p (a.early _)

theorem anchor_win (j : G.J) : a.Allowed (a.edge j) (S.X (a.anchor j)) :=
  a.allowed p (a.early _)

end Batch
end Voronoi.Exponent.NearFoot
