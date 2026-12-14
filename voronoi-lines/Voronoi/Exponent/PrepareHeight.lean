import Voronoi.Exponent.Anchor

/-!
# Tilting the axis on a normalized height band

The reference center remains horizontally closer to the axis
than every strictly positive perpendicular offset.
-/

namespace Voronoi.Exponent.NearFoot

open Set Finset Count Height Nearest
open scoped Classical

variable {χ : Option ℕ}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {S : Sample E χ} {N M X Y : E} {i j : Finset S.label} {x y : S.label}
variable {α β K H C t d r δ η ε θ γ μ : ℝ} {q n b : ℕ}

structure Prepared (S : Sample E χ) (N : E) (α θ : ℝ) (j : Finset S.label) : Prop where
  unit : ‖N‖ = 1
  pos : 0 < α
  small : α ≤ 1/100
  cap : θ ≤ 1
  diam : ∀ i ∈ S.M, S.d i ≤ θ
  hor : CloseAxis S N α
  near : SomeSmall S α
  height : ∀ i ∈ S.M, S.Z N i ∈ Icc (1/2:ℝ) 3
  mem : j ∈ S.M
  least : ∀ i ∈ S.M, S.d j ≤ S.d i
  zero : ∃ x ∈ j, S.Q j x = 0
  ref : ∀ x, 0 < ‖(S.L x).p‖ → ‖S.W N j‖ ≤ ‖(S.L x).p‖
  same : ∀ ⦃i⦄, i ∈ S.M → ∀ ⦃k⦄, k ∈ S.M → S.W N i = S.W N k → S.X i = S.X k

def Ready (α θ : ℝ) (S : Sample E χ) := ∃ N j, Prepared S N α θ j

theorem projection (unit : ‖M‖ = 1) (X : E) (t : ℝ) :
    ‖h M X‖ ≤ ‖X-t • M‖ := by
  have a := h_bound unit (X-t • M)
  have e : h M M = 0 := by
    rw [horizontal,alt,real_inner_self_eq_norm_sq,unit,one_pow,one_smul,sub_self]
  rwa [map_sub,map_smul,e,smul_zero,sub_zero] at a

namespace Anchored

variable (a : Anchored S N β θ j) (pb : 0 < β) (small : β ≤ 1/1000) (cap : θ ≤ 1)
include a

theorem lower (hi : i ∈ S.M) : 3/4 ≤ ‖S.X i‖ :=
  (a.height _ hi).1.trans ((le_abs_self _).trans (z_bound a.unit _))

include pb small cap

theorem upper (hi : i ∈ S.M) : ‖S.X i‖ ≤ 3 := by
  have bound : ‖h N (S.X i)‖ ≤ 2*β :=
    (a.hor _ hi).trans (mul_le_of_le_one_right (by positivity) ((a.diam i hi).trans cap))
  have g : z N (S.X i) ∈ Icc (3/4:ℝ) (9/4) := a.height i hi
  have d := norm_add_le (h N (S.X i)) (z N (S.X i) • N)
  rw [Height.split,norm_smul,Real.norm_eq_abs,a.unit,mul_one,
    abs_of_pos (by linarith only [g.1])] at d
  linarith only [bound,d,g.2,small]

theorem tilt (seed : Frame E) (pa : 0 < α) (tiny : α ≤ 1/100) (cost : 64*β ≤ α) :
    ∃ M, (∀ i ∈ S.M, ‖M-N‖ ≤ 7*(β*S.d i)) ∧ Prepared S M α θ j := by
  have pl := a.lower a.mem
  have pj : 0 < ‖S.X j‖ := by linarith only [pl]
  have px := mul_pos pb (S.positive_d j a.mem)
  obtain ⟨ε,p,lt,off⟩ := smaller univ (fun x => ‖(S.L x).p‖/3) px
  obtain ⟨M,u,near,inj⟩ := generic seed S (Frame.dir_unit pj) p
  have dir : ‖Frame.direction (S.X j)-N‖ ≤ 6*(β*S.d j) := by
    have d := normalized a.unit pj
      (show 0 ≤ z N (S.X j) by
        exact (by norm_num : (0:ℝ) ≤ 3/4).trans (a.height j a.mem).1)
    have h : ‖S.X j-z N (S.X j) • N‖ ≤ 2*β*S.d j := a.hor _ a.mem
    linarith only [d,h,mul_le_mul_of_nonneg_right pl (norm_nonneg
      (Frame.direction (S.X j)-N)),px]
  have close (i) (hi : i ∈ S.M) : ‖M-N‖ ≤ 7*(β*S.d i) := by
    linarith only [norm_sub_le_norm_sub_add_norm_sub M (Frame.direction (S.X j)) N,
      dir,near,lt,mul_le_mul_of_nonneg_left (a.least i hi) pb.le]
  refine ⟨M,close,u,pa,tiny,cap,a.diam,?_,?_,?_,a.mem,a.least,a.zero,?_,inj⟩
  · intro i hi
    have zcap : |z N (S.X i)| ≤ 3 := (z_bound a.unit _).trans (a.upper pb small cap hi)
    have r := projection u (S.X i) (z N (S.X i))
    have step : S.X i-z N (S.X i) • M = h N (S.X i)-z N (S.X i) • (M-N) := by
      rw [horizontal,smul_sub]; abel
    rw [step] at r
    refine (r.trans (norm_sub_le _ _)).trans ?_
    rw [norm_smul,Real.norm_eq_abs]
    have w : ‖h N (S.X i)‖ ≤ 2*β*S.d i := a.hor _ hi
    linarith only [w,mul_le_mul zcap (close i hi) (norm_nonneg _) (by norm_num),
      mul_le_mul_of_nonneg_right cost (S.positive_d i hi).le,
      mul_pos pb (S.positive_d i hi)]
  · intro i hi
    obtain ⟨x,hx,t⟩ := a.near i hi
    exact ⟨x,hx,t.trans (mul_le_mul_of_nonneg_right
      (by linarith only [cost,pb]) (S.positive_d i hi).le)⟩
  · intro i hi
    have b : ‖M-N‖ ≤ 7*β := (close i hi).trans (mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right pb.le ((a.diam i hi).trans cap)) (by norm_num))
    have h := (abs_real_inner_le_norm (M-N) (S.X i)).trans
      (mul_le_mul b (a.upper pb small cap hi) (norm_nonneg _) (by positivity))
    rw [inner_sub_left,← alt,← alt] at h
    have w : z N (S.X i) ∈ Icc (3/4:ℝ) (9/4) := a.height i hi
    rw [Sample.Z]
    exact ⟨by linarith only [w.1,(abs_le.mp h).1,small],
      by linarith only [w.2,(abs_le.mp h).2,small]⟩
  · intro x hp
    have hold := projection u (S.X j) ‖S.X j‖
    have e : S.X j-‖S.X j‖ • M = ‖S.X j‖ • (Frame.direction (S.X j)-M) := by
      rw [smul_sub,← Frame.dir_eq pj]
    rw [e,norm_smul,Real.norm_of_nonneg pj.le,norm_sub_rev] at hold
    exact (hold.trans (mul_le_mul (a.upper pb small cap a.mem) near
      (norm_nonneg _) (by norm_num))).trans (by
        linarith only [off x (mem_univ _) (by positivity)])

theorem prepare (seed : Frame E) (pa : 0 < α) (tiny : α ≤ 1/100) (cost : 64*β ≤ α) :
    Ready α θ S := by
  obtain ⟨M,_,p⟩ := a.tilt pb small cap seed pa tiny cost
  exact ⟨M,j,p⟩

end Anchored
theorem uniform (seed : Frame E) (pa : 0 < α) (small : α ≤ 1/100)
    (pt : 0 < θ) (cap : θ ≤ 1) (done : Solved (Ready α θ) q (E:=E)) : UniformHeight E q := by
  let β := α/1000000
  have pb : 0 < β := by unfold β; positivity
  have tiny : β ≤ 1/1000 := by unfold β; linarith only [small]
  have cost : 64*β ≤ α := by unfold β; linarith only [pa]
  have empty : Solved (fun S : Sample E => S.M = ∅) q := by
    refine Solved.single fun _ e _ h => ?_
    simp [e] at h
  have step : Solved (Root β θ) q (E:=E) := by
    refine (empty.either done).mono ?_
    rintro S (t|⟨N,j,a⟩)
    · exact .inl t
    · exact .inr (a.prepare pb tiny cap seed pa small cost)
  have init : Solved (Start β θ) q (E:=E) :=
    step.normalize fun _ s => anchor pb tiny cap s
  intro C big
  refine ⟨β,β,max (2*C) (4/θ),pb,by linarith only [tiny],pb,?_,?_⟩
  · unfold β
    linarith only [small]
  · intro H le
    have d := (div_le_iff₀ pt).mp ((le_max_right _ _).trans le)
    exact init.normalize fun _ s =>
      normalize big ((le_max_left _ _).trans le) (by linarith only [d]) s

end Voronoi.Exponent.NearFoot
