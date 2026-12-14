import Voronoi.Exponent.SideSlice

/-!
# Choosing every edge at a common slice

The only uniformity input is the separated predicate already used for
short arcs. Its cuts are pulled back to the original horizontal lengths.
-/

namespace Voronoi.Exponent.NearFoot

open Set Finset Count Height Nearest Local
open scoped Classical

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {S : Sample E} {N X Y T O : E} {i j o : Finset S.label} {x y : S.label}
variable {α θ η κ ζ δ ρ ξ d t ω τ ε K : ℝ} {q n m l D : ℕ}
variable {u : Node S N} {G : TestGraph S q} {A : Annuli n κ}
variable {s : Scale E} {f g : Frame E}

theorem scale_along (ne : s.N = N)
    (horizontal : Along (h N O) T (h N X) t (ε/2))
    (vertical : |z N X-z N O| * s.D ≤ ε/2*t) :
    Along (s.chart O) T (s.chart X) (t/s.D) ε := by
  have eq : s.chart X-s.chart O-(t/s.D) • T =
      s.D⁻¹ • (h N X-h N O-t • T)+(z N X-z N O) • N := by
    rw [← map_sub,chart_split,ne,map_sub,map_sub,div_eq_inv_mul,
      ← smul_smul,add_sub_right_comm,smul_sub _ _ (t • T)]
  unfold Local.Along
  rw [eq]
  refine (norm_add_le _ _).trans ?_
  have unit : ‖N‖ = 1 := ne ▸ s.unit
  rw [norm_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr s.pos),Real.norm_eq_abs,
    unit,mul_one,← div_eq_inv_mul,← mul_div_assoc,le_div_iff₀ s.pos,add_mul,
    div_mul_cancel₀ _ s.pos.ne']
  unfold Local.Along at horizontal
  linarith only [horizontal,vertical]

namespace Batch

variable (a : Batch G u A d ρ ζ)

structure Rays (g : Frame E) (ω : ℝ) : Prop where
  axis : g.N = N
  dir : ∀ k e, ‖u.ray (a.pick k e)-g.T‖ ≤ ω/16

structure SliceWins (g : Frame E) (ω t : ℝ) where
  point : G.edge → E
  win : ∀ e, a.Allowed e (point e)
  along : ∀ e, Along u.O g.T (h N (point e)) t ω
  across : ∀ e r, h N (point r-point e) =
    (inner ℝ (point r) g.e-inner ℝ (point e) g.e) • g.e

variable {a}
noncomputable def SliceWins.param (c : a.SliceWins g ω t) (e) := inner ℝ (c.point e) g.e

theorem SliceWins.injective (c : a.SliceWins g ω t) (p : Prepared S N α θ o) :
    Function.Injective c.param := by
  intro e r eq
  have d := c.across e r
  change _ = (c.param r-c.param e) • g.e at d
  rw [eq,sub_self,zero_smul,map_sub,sub_eq_zero] at d
  have same := a.equal p (c.win e) (c.win r) d
  have y := (c.win r).2
  rw [same] at y
  have x := (c.win e).2
  apply G.pair _ (mem_univ _) _ (mem_univ _)
  · exact of_not_not fun h => (x.left _ h).not_ge (y.left _ (Ne.symm h)).le
  · exact of_not_not fun h => (x.right _ h).not_ge (y.right _ (Ne.symm h)).le

theorem Rays.horizontal (r : a.Rays g ω) (k e) :
    Along u.O g.T (h N (S.X (a.pick k e))) (u.radius (a.pick k e)) (ω/16) := by
  let i := a.pick k e
  have pos : 0 < u.radius i := (A.lo_pos k).trans_le (a.dist k e).1
  change ‖S.W N i-u.O-u.radius i • g.T‖ ≤ ω/16*u.radius i
  rw [show S.W N i-u.O = u.radius i • u.ray i from Frame.dir_eq pos,
    ← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos pos,mul_comm (ω/16)]
  exact mul_le_mul_of_nonneg_left (r.dir k e) pos.le

theorem core_small (a : Batch G u A d ρ ζ) (gap : 16 ≤ ω*κ)
    (pw : 0 < ω) (k : Fin n) : u.core ≤ ω/16*A.lo k := by
  have h := mul_le_mul_of_nonneg_right gap A.core_pos.le
  rw [← a.core]
  linarith only [h,mul_le_mul_of_nonneg_left (A.near k) pw.le]

theorem Rays.mark (r : a.Rays g ω) (b : Accuracy ξ ω τ ρ ζ)
    (p : Prepared S N α θ o) (gap : 16 ≤ ω*κ) (ne : s.N = N) (eq : s.D = τ*d) (k e) :
    Along (s.chart a.centerPoint) g.T (S.Y s (a.pick k e)) (u.radius (a.pick k e)/s.D) (ω/4) := by
  let i := a.pick k e
  have pos : 0 < u.radius i := (A.lo_pos k).trans_le (a.dist k e).1
  obtain ⟨l,h⟩ := a.origin p.unit
  apply scale_along ne (X:=S.X i)
  · rw [l]
    exact (r.horizontal k e).trans (mul_le_mul_of_nonneg_right (by linarith only [b.pw]) pos.le)
  rw [h,eq]
  change |S.Z N i-S.Z N a.root| *(τ*d) ≤ _
  have small : u.radius a.root ≤ u.radius i := by
    refine (a.inside a.base).trans ((a.core_small gap b.pw k).trans ?_)
    linarith only [mul_le_mul_of_nonneg_right b.omega (A.lo_pos k).le,A.lo_pos k,
      show A.lo k ≤ u.radius i from (a.dist k e).1]
  have spread : |S.Z N i-S.Z N a.root| *d ≤ 3000*u.radius i := by
    linarith only [a.heights p (a.early a.base) (a.later k e),small]
  linarith only [mul_le_mul_of_nonneg_left spread b.pt.le,
    mul_le_mul_of_nonneg_right b.thin pos.le,mul_pos b.pt pos]


theorem Rays.select (r : a.Rays g ω) (b : Accuracy ξ ω τ ρ ζ)
    (p : Prepared S N α θ o) (gap : 16 ≤ ω*κ)
    (ne : s.N = N) (eq : s.D = τ*d) (cuts : AnnularCuts E q D) :
    ∃ C : Finset ℝ, C.card ≤ D ∧ ∀ k, (∀ t ∈ A.interval k, t ∉ C) →
      Nonempty (a.SliceWins g ω (A.lo k)) := by
  obtain ⟨C,c,sel⟩ := cuts.sep G s g (s.chart a.centerPoint) ω
  refine ⟨C.image (fun v => v*s.D),card_image_le.trans c,?_⟩
  intro k free
  have clear : ∀ t ∈ Icc (A.lo k/2/s.D) (2*A.hi k/s.D), t ∉ C := by
    intro t ht mem
    exact free (t*s.D) ⟨(div_le_iff₀ s.pos).mp ht.1,(le_div_iff₀ s.pos).mp ht.2⟩
      (mem_image_of_mem _ mem)
  have pl := A.lo_pos k
  have central : A.lo k/s.D ∈ Icc (A.lo k/2/s.D) (2*A.hi k/s.D) :=
    ⟨(div_le_div_iff_of_pos_right s.pos).mpr (by linarith),
      (div_le_div_iff_of_pos_right s.pos).mpr (by linarith only [A.valid k,pl])⟩
  have all (e) : ∃ X, Slice g (s.chart a.centerPoint) (A.lo k/s.D) ω (s.chart X) ∧
      Both s G.A G.B (G.l e) (G.m e) (s.chart X) := by
    have d := a.dist k e
    obtain ⟨t,ht,sl⟩ := (r.mark b p gap ne eq k e).slice (ξ:=ω)
      (div_pos (pl.trans_le d.1) s.pos) (by linarith only [b.omega]) (by linarith)
    have ht' : t ∈ Icc (A.lo k/2/s.D) (2*A.hi k/s.D) := by
      refine ⟨le_trans ?_ ht.1,ht.2.trans ?_⟩
      · rw [div_right_comm]
        gcongr; exact s.pos.le; exact d.1
      · rw [← mul_div_assoc]
        gcongr; exact s.pos.le; exact d.2
    obtain ⟨Y,y,w⟩ := sel _ _ clear e (mem_univ _) t ht'
      ⟨_,sl,Sample.chart_win s G (a.hit k e)⟩ _ central
    exact ⟨s.physical Y,by rw [s.chart_physical]; exact y,by rw [s.chart_physical]; exact w⟩
  choose X sl w using all
  have axis := ne.trans r.axis.symm
  have v e := a.slice_to_window b axis r.axis eq pl ((A.valid k).trans (a.cap k)) (sl e)
  refine ⟨X,fun e => ⟨(v e).1,unchart (w e)⟩,fun e => (v e).2,?_⟩
  intro e j
  rw [← r.axis]
  exact transverse_horizontal axis (sl e) (sl j)

end Batch
end Voronoi.Exponent.NearFoot
