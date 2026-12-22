import Voronoi.Ribbon.Colors

/-!
# An upper bound on the radius of a matching intruder
-/

namespace Voronoi.Ribbon

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse Bundle
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v : S.label}
variable {N O Z T X Y U V : R3} {a b d m r s c θ τ ε δ σ h A B C D E H K M R ρ κ : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {z : Finset S.label → R3} {g : Finset S.label → Finset S.label}
variable {f : ℕ → ℕ} {w : Finset S.label → ℝ}

open ContactOrder

theorem lengths (p : Pose S i) (l : 4000*S.d i < S.r i) :
    ‖S.X i‖ ≤ 2*S.r i ∧ S.r i ≤ 2*‖S.X i‖ := by
  have b := abs_le.mp (radius_gap p)
  constructor <;> linarith only [b.1,b.2,l,p.pd]

theorem make_pose (m : i ∈ S.M) (l : 4000*S.d i < S.r i)
    (a : x ∈ i) (s : ‖S.Q i x‖ ≤ S.d i) : Pose S i := by
  have d := S.positive_d _ m
  refine ⟨m,(Guard.view_normal m a (by linarith only [l,s,d])).1,?_⟩
  intro u e
  have k : dist (S.Q i u) (S.Q i x) ≤ S.d i := (S.s.mark _ m).spread _ e _ a
  rw [dist_eq_norm] at k
  linarith only [k,d,s,norm_le_norm_sub_add (S.Q i u) (S.Q i x)]

theorem angular_cap (p : Guard.Cap S) (m : i ∈ S.M) (n : j ∈ S.M)
    (a : x ∈ i) (b : u ∈ j) (l : 10*‖S.Q i x‖ ≤ S.r i) (r : 10*‖S.Q j u‖ ≤ S.r j) :
    ‖view S i-view S j‖ ≤ 1 := by
  have h := (Guard.view_normal m a l).2.1
  have t := (Guard.view_normal n b r).2.1
  linarith only [norm_sub_le_norm_sub_add_norm_sub (view S i) (normal S i x) (view S j),
    norm_sub_le_norm_sub_add_norm_sub (normal S i x) (normal S j u) (view S j),
    h,t,norm_sub_rev (view S j) (normal S j u),p _ m _ a _ n _ b]

theorem barrier (w₀ : SiteData P S c ε M h θ) (cap : Guard.Cap S)
    (length : ∀ i ∈ S.M, 4000*S.d i < S.r i) (m : i ∈ S.M) (n : j ∈ S.M)
    (a : x ∈ i) (d : u ∈ j) (sx : ‖S.Q i x‖ ≤ S.d i/100) (su : ‖S.Q j u‖ = 0)
    (near : S.d j ≤ 2*S.d i) :
    S.r j ≤ 4*jump M*S.r i := by
  by_contra! deny
  have t := w₀.tune
  have pd := S.positive_d _ m
  have p := make_pose m (length _ m) a (by linarith only [sx,pd])
  have q := make_pose n (length _ n) d (by linarith only [su,S.positive_d _ n])
  have ord : jump M*‖S.X i‖ ≤ ‖S.X j‖ := by
    linarith only [deny,(lengths q (length _ n)).2,
      mul_le_mul_of_nonneg_left (lengths p (length _ m)).1
        (by linarith only [jump_large t.big] : 0 ≤ jump M)]
  have o : 4*‖S.X i‖ ≤ ‖S.X j‖ := by
    linarith only [ord,p.length,mul_le_mul_of_nonneg_right (jump_large t.big) p.length.le]
  have low := w₀.patch.lower p q a d sx (by linarith only [su,pd]) ord
  have b₀ := angular_cap cap m n a d (by linarith only [length _ m,pd,sx])
    (by linarith only [length _ n,q.pd,su])
  have cmp : mass S j ≤ mass S i := by
    apply le_of_mul_le_mul_left _ p.length
    linarith only [mul_le_mul_of_nonneg_right o q.ma.le,p.moment,q.moment,
      pow_le_pow_left₀ q.pd.le near 2]
  have high := t.compare p.ma cmp (w₀.upper p q b₀)
  linarith only [low,high,mul_pos (by linarith only [t.big] : 0 < M) p.ma,
    mul_le_mul_of_nonneg_right (P.atQ 0).large
      (mul_nonneg w₀.patch.ph.le (norm_nonneg (view S i-view S j)))]

end
end Voronoi.Ribbon

