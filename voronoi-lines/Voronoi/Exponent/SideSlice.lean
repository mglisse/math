import Voronoi.Exponent.SideAccuracy

/-!
# Horizontal slices in a thin chart

The same predicate as in the separated annulus test selects all
edges at one horizontal coordinate, with the original height
constrained by the small width of the slice.
-/

namespace Voronoi.Exponent.NearFoot

open Set Finset Count Height Nearest Local
open scoped Classical

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {S : Sample E} {N X Y T O : E} {i j o : Finset S.label} {x y : S.label}
variable {α θ η κ ζ δ ρ ξ d t ω τ ε K : ℝ} {q n m l D : ℕ}
variable {u : Node S N} {G : TestGraph S q} {A : Annuli n κ}
variable {s : Scale E} {f g : Frame E}

theorem horizontal_slice (ne : s.N = N)
    (x : Slice g (s.chart O) (t/s.D) ω (s.chart X))
    (flat : z N g.T = 0) :
    Along (h N O) g.T (h N X) t ω ∧ |z N X-z N O| ≤ ω*(t/s.D) := by
  have b := x.close
  have w := (h_bound s.unit _).trans b
  rw [map_sub,map_sub,Scale.chart_h,Scale.chart_h,map_smul,ne,
    show h N g.T = g.T by simp [horizontal,flat],
    ← smul_sub,div_eq_inv_mul,← smul_smul,← smul_sub,norm_smul,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr s.pos)] at w
  rw [mul_left_comm ω] at w
  have q := (z_bound s.unit _).trans b
  rw [map_sub,map_sub,Scale.chart_z,Scale.chart_z,map_smul,ne,flat,smul_zero,sub_zero] at q
  exact ⟨(mul_le_mul_iff_right₀ (inv_pos.mpr s.pos)).mp w,q⟩

theorem transverse_horizontal (ne : s.N = g.N)
    (x : Slice g O t ω (s.chart X)) (y : Slice g O t ω (s.chart Y)) :
    h g.N (Y-X) = (inner ℝ Y g.e-inner ℝ X g.e) • g.e := by
  have q := x.perp y
  rw [← map_sub,chart_split,ne,inner_add_left,real_inner_smul_left,real_inner_smul_left,g.NT,
    mul_zero,add_zero] at q
  have perp := (mul_eq_zero.mp q).resolve_left (inv_ne_zero s.pos.ne')
  have l := g.split (h g.N (Y-X))
  rw [perp,zero_smul,real_inner_comm g.N,← alt,Height.right g.normN,zero_smul,zero_add,
    zero_add] at l
  rw [l]
  rw [horizontal,inner_sub_left,real_inner_smul_left,g.Ne,mul_zero,
    sub_zero,inner_sub_left]

theorem unchart {e : G.edge} (v : Both s G.A G.B (G.l e) (G.m e) (s.chart X)) :
    Mixed.Win G.A G.B (G.l e) (G.m e) X := by
  have eq (b : Site E) : s.f b (s.chart X) = b.score X/s.D^2 := by
    rw [Scale.f,s.physical_chart]
  have p := sq_pos_of_pos s.pos
  refine ⟨?_,?_,?_⟩
  · have q := v.tie
    rwa [eq,eq,div_left_inj' p.ne'] at q
  · intro j ne
    have q := v.left j ne
    rwa [eq,eq,div_lt_div_iff_of_pos_right p] at q
  · intro j ne
    have q := v.right j ne
    rwa [eq,eq,div_lt_div_iff_of_pos_right p] at q

namespace Batch

variable (a : Batch G u A d ρ ζ)
include a

noncomputable def centerPoint := u.O+a.z0 • N

theorem origin (unit : ‖N‖ = 1) : h N a.centerPoint = u.O ∧ z N a.centerPoint = a.z0 := by
  have h : z N a.centerPoint = a.z0 := by
    rw [centerPoint,map_add,u.flat,map_smul,alt N N,real_inner_self_eq_norm_sq,unit,
      one_pow,smul_eq_mul,mul_one,zero_add]
  exact ⟨by rw [horizontal,h,centerPoint,add_sub_cancel_right],h⟩

theorem slice_to_window (b : Accuracy ξ ω τ ρ ζ) (ne : s.N = g.N) (ng : g.N = N)
    (eq : s.D = τ*d) (pt : 0 < t) (small : t ≤ ζ*d)
    (x : Slice g (s.chart a.centerPoint) (t/s.D) ω (s.chart X)) :
    a.Window X ∧ Along u.O g.T (h N X) t ω := by
  have unit : ‖N‖ = 1 := ng ▸ g.normN
  obtain ⟨l,r⟩ := horizontal_slice (ne.trans ng) x (by rw [← ng,alt,g.NT])
  rw [(a.origin unit).1] at l
  rw [(a.origin unit).2] at r
  refine ⟨⟨?_,r.trans ?_⟩,l⟩
  · have v := norm_le_norm_sub_add (h N X-u.O) (t • g.T)
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos pt,g.normT,mul_one] at v
    unfold Local.Along at l
    linarith only [v,l,small,mul_le_mul_of_nonneg_right b.omega pt.le,
      mul_le_mul_of_nonneg_right b.span a.pd.le,mul_pos a.pz a.pd]
  · rw [← mul_div_assoc,div_le_iff₀ s.pos,eq]
    linarith only [mul_le_mul_of_nonneg_right b.omega pt.le,small,
      mul_le_mul_of_nonneg_right b.window a.pd.le,mul_pos a.pz a.pd]

end Batch
end Voronoi.Exponent.NearFoot
