import Voronoi.Fan.Secants
import Voronoi.Arbitrary.Lines

/-!
# An explicit continuous correction onto a moving bisector
-/

namespace Voronoi.Exposure

open Finset Exponent Exponent.Nearest Set Filter
open scoped Classical Topology
noncomputable section

variable {α : Type} {L B : α → Site R3} {S T U V : Finset α}
variable {i j k l : α} {x y z p v w e : R3} {t r s : ℝ} {a b d m n G : ℕ}

open Fan

def square (L : α → Site R3) (i j : α) (v : R3) :=
  ((inner ℝ (L i).u v)^2 - (inner ℝ (L j).u v)^2)/2

theorem shift (L : α → Site R3) (i j : α) (x v : R3) (t : ℝ) :
    gap L i j (x+t • v) = gap L i j x + t * inner ℝ (grad L i j x) v + t^2*square L i j v := by
  rw [gap,gap,Arbitrary.expand_score,Arbitrary.expand_score,grad,inner_sub_left,square]
  ring

def disc (L : α → Site R3) (i j : α) (n x : R3) :=
  (inner ℝ (grad L i j x) n)^2 - 4*square L i j n*gap L i j x

def denom (L : α → Site R3) (i j : α) (n x : R3) :=
  inner ℝ (grad L i j x) n + Real.sqrt (disc L i j n x)

/-- Use the near root, rationalized so this works for linear
bisectors as well. The normal n stays fixed as the lines vary. -/
def correct (L : α → Site R3) (i j : α) (n x : R3) :=
  x + (-2*gap L i j x / denom L i j n x) • n

theorem near_root {a b c u : ℝ} (p : 0 < b+u) (q : u^2 = b^2-4*a*c) :
    c + (-2*c/(b+u))*b + (-2*c/(b+u))^2*a = 0 := by
  field_simp
  linear_combination c*q

structure Base (L : α → Site R3) (i j : α) (x n : R3) : Prop where
  tie : gap L i j x = 0
  trans : 0 < inner ℝ (grad L i j x) n

variable {N : R3}

theorem Base.id (g : Base L i j x N) : correct L i j N x = x := by
  simp [correct,g.tie]

theorem Base.pos (g : Base L i j x N) : 0 < denom L i j N x :=
  add_pos_of_pos_of_nonneg g.trans (Real.sqrt_nonneg _)

@[fun_prop] theorem continuous_disc (i j : α) (n : R3) :
    Continuous (fun q : (α → Site R3) × R3 => disc q.1 i j n q.2) := by
  unfold disc gap grad square Site.score Site.foot Site.atStation Site.station
  fun_prop

@[fun_prop] theorem continuous_denom (i j : α) (n : R3) :
    Continuous (fun q : (α → Site R3) × R3 => denom q.1 i j n q.2) := by
  unfold denom
  exact Continuous.add (by unfold grad Site.foot Site.atStation Site.station; fun_prop)
    (continuous_disc i j n).sqrt

theorem Base.around (g : Base L i j x N) :
    ∀ᶠ q : (α → Site R3) × R3 in 𝓝 (L,x),
      ContinuousAt (fun z : (α → Site R3) × R3 => correct z.1 i j N z.2) q ∧
        gap q.1 i j (correct q.1 i j N q.2) = 0 := by
  have u : 0 < disc L i j N x := by
    rw [disc,g.tie,mul_zero,sub_zero]
    exact sq_pos_of_pos g.trans
  filter_upwards [((continuous_denom i j N).continuousAt (x:=(L,x))).eventually_const_lt g.pos,
    ((continuous_disc i j N).continuousAt (x:=(L,x))).eventually_const_lt u] with q d r
  constructor
  · have c : Continuous (fun z : (α → Site R3) × R3 => gap z.1 i j z.2) := by
      unfold gap Site.score Site.station
      fun_prop
    exact continuousAt_snd.add (((continuousAt_const.mul c.continuousAt).div
      (continuous_denom i j N).continuousAt d.ne').smul continuousAt_const)
  · rw [correct,shift]
    exact near_root d (Real.sq_sqrt r.le)

end
end Voronoi.Exposure
