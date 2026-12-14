import Voronoi.Exponent.PlanePair

/-!
# The flat comparison plane on the smaller side

Using a fixed small multiple of d as horizontal unit makes the
Lipschitz motion in height a small error, uniformly in the edge.
-/

namespace Voronoi.Exponent.NearFoot

open Set Finset Count Height Nearest Local
open scoped Classical

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {S : Sample E} {N X Y T O : E} {i j o : Finset S.label} {x y : S.label}
variable {α θ η κ ζ δ ρ ξ d t ω τ ε K : ℝ} {q n m l D : ℕ}
variable {u : Node S N} {G : TestGraph S q} {A : Annuli n κ}
variable {s : Scale E} {f g : Frame E}

namespace Batch

variable (a : Batch G u A d ρ ζ) (p : Prepared S N α θ o)
variable (cap : θ ≤ 1/100000) {e r : G.edge}
include a

variable (b : Accuracy ξ ω τ ρ ζ)
include p cap

theorem limit : d ≤ 1/10000 := (a.scale_min (G.m a.base)).trans (a.tiny_scale p cap _)

include b

noncomputable def thin (a : Batch G u A d ρ ζ) (p : Prepared S N α θ o)
    (cap : θ ≤ 1/100000) (b : Accuracy ξ ω τ ρ ζ) : Scale E where
  N := N
  unit := p.unit
  D := τ*d
  pos := mul_pos b.pt a.pd
  small := by
    linarith only [mul_le_mul_of_nonneg_right b.tau a.pd.le,a.limit p cap]

noncomputable def flat (a : Batch G u A d ρ ζ) (p : Prepared S N α θ o)
    (cap : θ ≤ 1/100000) (b : Accuracy ξ ω τ ρ ζ) : Plane u τ d where
  s := a.thin p cap b
  axis := rfl
  wide := le_rfl
  O := S.X a.root
  start := a.inside _
  L := 0
  bound := by rw [norm_zero,mul_zero]; norm_num
  P := N
  M := N
  pn := p.unit
  mn := p.unit
  margin := by rw [real_inner_self_eq_norm_sq,p.unit]; norm_num
  normal := by
    intro X h
    rw [lift,inner_zero_right,mul_zero,zero_smul,add_zero,real_inner_comm,← alt,h]

theorem flat_close (x : a.Allowed e X) (y : a.Allowed r Y) :
    (a.flat p cap b).Close (Y-X) ω := by
  change |z N (Y-X)-inner ℝ (h N (Y-X)) (0:E)| ≤ ω/(τ*d) * ‖h N (Y-X)‖
  rw [inner_zero_right,sub_zero]
  refine (a.lipschitz p x y).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  rw [div_le_div_iff₀ a.pd (mul_pos b.pt a.pd)]
  linarith only [mul_le_mul_of_nonneg_right b.thin a.pd.le,mul_pos b.pt a.pd]

theorem flat_align (i : G.I) :
    Aligned N ((a.thin p cap b).A (G.A i) ((a.thin p cap b).chart (S.X a.root)))
      100000000 ξ := by
  let s := a.thin p cap b
  let X := S.X a.root
  let Q := (G.A i).foot X
  have axis : s.N = N := rfl
  have unit : s.D = τ*d := rfl
  have bound : ‖Q‖ ≤ 6*(ρ*d) := (a.small_at_root p i).1
  have small : ‖Q‖ ≤ 1/4 := by
    linarith only [bound,mul_le_mul_of_nonneg_right a.loose a.pd.le,a.limit p cap]
  have low : 1/2 ≤ z N X := (p.height _ (a.initial a.base).mem).1
  have near : ‖h N X‖ ≤ 2*ρ*d := (u.horizontal _).trans (by
    linarith only [a.center,(a.early a.base).2,mul_le_mul_of_nonneg_right a.le a.pd.le])
  refine ⟨z N (X-Q),?_,?_⟩
  · rw [map_sub]
    linarith only [low,small,(abs_le.mp (z_bound p.unit Q)).2]
  change ‖s.A (G.A i) (s.chart X)-z N (X-Q) • N‖ ≤ ξ
  rw [Scale.A,s.physical_chart,Site.residual,chart_split,axis]
  change ‖s.D⁻¹ • h N (X-Q)+z N (X-Q) • N-z N (X-Q) • N‖ ≤ ξ
  rw [add_sub_cancel_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr s.pos),
    ← div_eq_inv_mul,div_le_iff₀ s.pos,unit,map_sub]
  linarith only [norm_sub_le (h N X) (h N Q),near,(h_bound p.unit _).trans bound,
    mul_le_mul_of_nonneg_right b.align a.pd.le,mul_pos a.pos a.pd]

theorem flat_pair (i j : G.I) : (a.flat p cap b).Pair a ω ξ G.A G.l i j := by
  refine ⟨?_,fun l _ => a.flat_align p cap b l,fun x _ => a.flat_close p cap b (a.root_win p) x,
    fun x _ y _ => a.flat_close p cap b x y⟩
  intro l _
  have small : |z N (G.A l).u| ≤ ρ*d :=
    (le_add_of_nonneg_left (norm_nonneg _)).trans ((u.ord _).trans (a.left l))
  have bnd : |z N (G.A l).u| ≤ 1*(τ*d) := by
    have le : ρ ≤ τ := by
      linarith only [b.align,mul_le_mul_of_nonneg_left b.tiny b.pt.le,b.pr]
    linarith only [small,mul_le_mul_of_nonneg_right le a.pd.le]
  exact (Scale.direction_size (s:=(a.flat p cap b).s) (a:=G.A l) (C:=1) bnd).trans (by norm_num)

end Batch
end Voronoi.Exponent.NearFoot
