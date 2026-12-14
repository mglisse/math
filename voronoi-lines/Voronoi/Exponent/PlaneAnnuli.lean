import Voronoi.Exponent.SidePlane

/-!
# Changing radial intervals for a single comparison

Both the change of origin and the change of speed are allowed for a
single pair. The index of each outer annulus is unchanged.
-/

namespace Voronoi.Exponent.NearFoot

open Set Finset Count Height Nearest Local
open scoped Classical

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {S : Sample E} {N X Y T O : E} {i j o : Finset S.label} {x y : S.label}
variable {α θ η κ ζ δ ρ ξ d t ω τ ε K : ℝ} {q n m l D : ℕ}
variable {u : Node S N} {G : TestGraph S q} {A : Annuli n κ}
variable {s : Scale E} {f g : Frame E}

namespace Plane

variable (v : Plane u τ d)
include v

noncomputable def stretch (A : Annuli n κ) : Annuli n (κ/5000) where
  core := 5000*A.core/v.s.D
  lo k := A.lo k/v.s.D
  hi k := 1201*A.hi k/v.s.D
  core_pos := div_pos (mul_pos (by norm_num) A.core_pos) v.s.pos
  lo_pos k := div_pos (A.lo_pos _) v.s.pos
  valid k := (div_le_div_iff_of_pos_right v.s.pos).mpr (by linarith only [A.lo_pos k,A.valid k])
  near k := by
    rw [← mul_div_assoc,div_le_div_iff_of_pos_right v.s.pos]
    linarith only [A.near k]
  gaps := by
    intro k j lt
    rw [← mul_div_assoc,div_le_div_iff_of_pos_right v.s.pos]
    linarith only [A.gaps lt,A.lo_pos j]

theorem fits (a : Batch G u A d ρ ζ) (b : Accuracy ξ ω τ ρ ζ) (wide : 80000 ≤ ξ^2*κ) :
    (v.stretch A).Fits ξ 1 := by
  refine ⟨b.px,b.tiny,by linarith only [wide],?_⟩
  intro k
  change 2*(1201*A.hi k/v.s.D) ≤ 1
  rw [← mul_div_assoc,div_le_iff₀ v.s.pos]
  linarith only [a.cap k,v.wide,mul_le_mul_of_nonneg_right b.cap a.pd.le,
    mul_pos a.pz a.pd]

theorem radial (ng : g.N = N) (k) (r : t ∈ Icc (A.lo k) (A.hi k)) :
    t*‖v.U g‖/v.s.D ∈ (v.stretch A).interval k := by
  have p := (A.lo_pos k).trans_le r.1
  change t*‖v.U g‖/v.s.D ∈ Icc (A.lo k/v.s.D/2) (2*(1201*A.hi k/v.s.D))
  constructor
  · rw [div_right_comm,div_le_div_iff_of_pos_right v.s.pos]
    linarith only [r.1,p,mul_le_mul_of_nonneg_left (v.speed ng) p.le]
  · rw [← mul_div_assoc,div_le_div_iff_of_pos_right v.s.pos]
    have h : ‖v.U g‖ ≤ 1201 := v.size g.normT
    linarith only [r.2,p,mul_le_mul_of_nonneg_left h p.le]

theorem close_height (x : v.Close X ω) (b : Accuracy ξ ω τ ρ ζ) :
    |z N X| * v.s.D ≤ 1201*‖h N X‖ := by
  have a := abs_sub_abs_le_abs_sub (z N X) (inner ℝ (h N X) v.L)
  have x' := mul_le_mul_of_nonneg_right (a.trans x) v.s.pos.le
  rw [mul_right_comm _ _ v.s.D,div_mul_cancel₀ _ v.s.pos.ne'] at x'
  linarith only [x',mul_le_mul_of_nonneg_right (abs_real_inner_le_norm (h N X) v.L) v.s.pos.le,
    mul_le_mul_of_nonneg_left v.bound (norm_nonneg (h N X)),
    mul_le_mul_of_nonneg_right b.omega (norm_nonneg (h N X)),norm_nonneg (h N X)]

theorem inner_size (a : Batch G u A d ρ ζ) (b : Accuracy ξ ω τ ρ ζ)
    (x : v.Close (X-v.O) ω) (r : ‖h N X-u.O‖ ≤ u.core) :
    ‖v.s.chart X-v.s.chart v.O‖ ≤ (v.stretch A).core := by
  rw [← map_sub]
  refine (v.s.chart_size _).trans ?_
  change _ ≤ 5000*A.core/v.s.D
  rw [v.axis,a.core,le_div_iff₀ v.s.pos,add_mul,div_mul_cancel₀ _ v.s.pos.ne']
  have m : ‖h N (X-v.O)‖ ≤ 2*u.core := by
    rw [map_sub,← sub_sub_sub_cancel_right _ _ u.O]
    linarith only [norm_sub_le (h N X-u.O) (h N v.O-u.O),r,v.start]
  linarith only [m,v.close_height x b,norm_nonneg (h N (X-v.O))]

theorem chart_error (b : Accuracy ξ ω τ ρ ζ) (x : v.Close X ω)
    (r : ‖h N X-t • g.T‖ ≤ 2*ω*t) (pt : 0 < t) :
    ‖v.s.chart X-(t/v.s.D) • v.U g‖ ≤ 2500*ω*(t/v.s.D) := by
  have m := norm_le_norm_sub_add (h N X) (t • g.T)
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos pt,g.normT,mul_one] at m
  have c : ‖h N X‖ ≤ 3*t := by linarith only [m,r,mul_le_mul_of_nonneg_right b.omega pt.le,pt]
  have zc : |z N X-t*inner ℝ g.T v.L| * v.s.D ≤ 2450*ω*t := by
    have e := abs_real_inner_le_norm (h N X-t • g.T) v.L
    rw [inner_sub_left,real_inner_smul_left] at e
    have w := mul_le_mul_of_nonneg_right x v.s.pos.le
    rw [mul_right_comm (ω/v.s.D),div_mul_cancel₀ _ v.s.pos.ne'] at w
    have zz := mul_le_mul_of_nonneg_right (e.trans
      (mul_le_mul_of_nonneg_right r (norm_nonneg _))) v.s.pos.le
    linarith only [zz,w,mul_le_mul_of_nonneg_right
      (abs_sub_le (z N X) (inner ℝ (h N X) v.L) (t*inner ℝ g.T v.L)) v.s.pos.le,
      mul_le_mul_of_nonneg_left v.bound (mul_pos b.pw pt).le,
      mul_le_mul_of_nonneg_left c b.pw.le,mul_pos b.pw pt]
  have eq : v.s.chart X-(t/v.s.D) • v.U g =
      v.s.D⁻¹ • (h N X-t • g.T)+(z N X-t*inner ℝ g.T v.L) • N := by
    rw [chart_split,v.axis,U,lift,smul_add,smul_smul,← mul_assoc,div_mul_cancel₀ _ v.s.pos.ne',
      div_eq_inv_mul,smul_sub,smul_smul,sub_smul]
    abel
  rw [eq]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr v.s.pos),
    v.unit,mul_one,← div_eq_inv_mul,← mul_div_assoc,le_div_iff₀ v.s.pos,add_mul,
    div_mul_cancel₀ _ v.s.pos.ne']
  linarith only [r,zc,mul_pos b.pw pt]


theorem in_tube (a : Batch G u A d ρ ζ) (b : Accuracy ξ ω τ ρ ζ)
    (ng : g.N = N) (gap : 16 ≤ ω*κ)
    (x : v.Close (X-v.O) ω) {k} (r : t ∈ Icc (A.lo k) (A.hi k))
    (along : Along u.O g.T (h N X) t ω) (f : Frame E) :
    InTube f (v.s.chart v.O) (v.ray g) 100000000 ξ
      ((v.stretch A).interval k) (v.s.chart X) := by
  have p := (A.lo_pos k).trans_le r.1
  have pu := zero_lt_one.trans_le (v.speed ng)
  have st : ‖h N (X-v.O)-t • g.T‖ ≤ 2*ω*t := by
    rw [map_sub,← sub_sub_sub_cancel_right (h N X) (h N v.O) u.O,sub_right_comm]
    unfold Local.Along at along
    linarith only [norm_sub_le (h N X-u.O-t • g.T) (h N v.O-u.O),along,v.start,
      a.core_small gap b.pw k,mul_le_mul_of_nonneg_left r.1 b.pw.le,mul_pos b.pw p]
  have line : Along (v.s.chart v.O) (v.ray g) (v.s.chart X) (t*‖v.U g‖/v.s.D) ξ := by
    have eq : t*‖v.U g‖/v.s.D = t/v.s.D * ‖v.U g‖ := by ring
    unfold Local.Along
    rw [eq,← smul_smul,ray,← Frame.dir_eq pu,← map_sub]
    refine (v.chart_error b x st p).trans ?_
    have l : 2500*ω ≤ ξ*‖v.U g‖ := by
      linarith only [mul_le_mul_of_nonneg_left (v.speed ng) b.px.le,b.motion,b.pw]
    linarith only [mul_le_mul_of_nonneg_right l (div_pos p v.s.pos).le]
  obtain ⟨Z,tube,eq⟩ := line.tube f.N (div_pos (mul_pos p pu) v.s.pos)
    (le_refl ξ) (by norm_num : (0:ℝ) ≤ 100000000)
  exact ⟨_,v.radial ng _ r,Z,tube,eq.symm⟩

end Plane
end Voronoi.Exponent.NearFoot
