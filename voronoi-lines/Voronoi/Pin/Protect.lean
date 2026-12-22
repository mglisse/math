import Voronoi.Pin.Support

/-!
# A close pair prevents a much larger ball from approaching
-/

namespace Voronoi.Pin

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse Bundle
open scoped Classical
noncomputable section

variable {S : Sample R3} {i j k l : Finset S.label} {x y u v : S.label}
variable {N O T X Y U V : R3} {a b d m r s c θ τ ε δ σ A B C D E H K M R ρ κ : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles} {F : S.label → S.label → Prop}
variable {f : ℕ → ℕ} {w : Finset S.label → ℝ}

structure Small (τ ρ : ℝ) : Prop where
  pt : 0 < τ
  pr : 0 < ρ
  tiny : ρ ≤ 1/100
  fit : 1000*cost τ*ρ ≤ 1

theorem choose_small (a : 0 < τ) : ∃ ρ, Small τ ρ := by
  have q := cost_pos a
  refine ⟨min (1/100) (1/(1000*cost τ)),a,by positivity,min_le_left _ _,?_⟩
  rw [mul_comm,← le_div_iff₀ (by positivity : 0 < 1000*cost τ)]
  exact min_le_right _ _

def Close (S : Sample R3) (N : R3) (θ ρ : ℝ) (i : Finset S.label) (x : S.label) :=
  ∃ y, S.Hit i x y ∧
    dist (stretch N θ (S.Q i x)) (stretch N θ (S.Q i y)) ≤ ρ*S.d i

open ContactOrder

theorem protect_origin (p : Cone τ θ N S) (c : Guard.Cap S) (b : Small τ ρ)
    (a : S.Hit i x y) (m : j ∈ S.M) (h : u ∈ j) (zero : S.Q i x = 0)
    (hy : dist (stretch N θ (S.Q i y)) (stretch N θ 0) ≤ ρ*S.d i)
    (hu : dist (stretch N θ (S.Q j u)) (stretch N θ 0) ≤ ρ*S.d i) :
    S.r j ≤ 8*S.r i := by
  by_contra! r
  have d := S.positive_d _ a.mem
  have l := p.length _ a.mem
  have tiny : ρ*S.d i ≤ S.d i/10 := by
    linarith only [mul_le_mul_of_nonneg_right b.tiny d.le,d]
  have hx : dist (stretch N θ (S.Q i x)) (stretch N θ 0) ≤ ρ*S.d i := by
    rw [zero,dist_self]
    exact (mul_pos b.pr d).le
  obtain ⟨sx,px⟩ := p.radius a.mem a.left hx
  obtain ⟨sy,py⟩ := p.radius a.mem a.right hy
  obtain ⟨su,pu⟩ := p.radius m h hu
  obtain ⟨f,w,e⟩ := Guard.view_normal a.mem a.left (by linarith only [sx,tiny,l,d])
  obtain ⟨g,z,t⟩ := Guard.view_normal m h (by linarith only [su,tiny,l,r,d])
  have ord : 2*‖S.X i‖ ≤ ‖S.X j‖ := by
    linarith only [r,(abs_le.mp e).2,(abs_le.mp t).1,sx,su,tiny,d,l]
  have q : Pose S i := by
    refine ⟨a.mem,f,?_⟩
    intro v hv
    have j : dist (S.Q i v) (S.Q i x) ≤ S.d i := (S.s.mark _ a.mem).spread _ hv _ a.left
    rw [zero,dist_zero_right] at j
    linarith only [d,j]
  have cap : ‖view S i-view S j‖ ≤ 1 := by
    linarith only [norm_sub_le_norm_sub_add_norm_sub (view S i) (normal S i x) (view S j),
      norm_sub_le_norm_sub_add_norm_sub (normal S i x) (normal S j u) (view S j),
      w,z,norm_sub_rev (view S j) (normal S j u),c _ a.mem _ a.left _ m _ h]
  let R := 2*ρ*aperture S i
  have pr : 0 < R := mul_pos (mul_pos (by norm_num) b.pr) q.ap
  have e₁ : ρ*S.d i ≤ R*‖S.X i‖ := by
    unfold R
    linarith only [congrArg (ρ*·) q.spread,mul_pos b.pr d]
  have e₂ : 2*θ*(ρ*S.d i) = θ*R*‖S.X i‖ := by
    unfold R
    rw [← q.spread]
    ring
  have order : ‖S.X i‖ ≤ ‖S.X j‖ := by linarith only [f,ord]
  have sight : Sight θ R S i j u :=
    ⟨q,m,g,h,cap,order,pu.trans_eq e₂,
      (su.trans e₁).trans (mul_le_mul_of_nonneg_left order pr.le),pr⟩
  have upper := sight.angle p a b.pt ⟨sx.trans e₁,px.trans_eq e₂⟩ ⟨sy.trans e₁,py.trans_eq e₂⟩
  have lower := separation p q m a.left h ord (su.trans tiny) (by
    rw [zero,dist_comm]
    linarith only [hu,tiny,d])
  unfold R at upper
  linarith only [lower,upper,mul_le_mul_of_nonneg_right b.fit q.ap.le,q.ap]

theorem protect (p : Cone τ θ N S) (c : Guard.Cap S) (b : Small τ ρ)
    (a : Close S N θ ρ i x) (m : j ∈ S.M) (h : u ∈ j)
    (near : dist (stretch N θ (S.Q j u)) (stretch N θ (S.Q i x)) ≤ ρ*S.d i) :
    S.r j ≤ 8*S.r i := by
  obtain ⟨y,a,hy⟩ := a
  let O := S.Q i x
  suffices (S.inUnits O one_pos).r j ≤ 8*(S.inUnits O one_pos).r i by
    change S.r j/1 ≤ 8*(S.r i/1) at this
    rwa [div_one,div_one] at this
  refine protect_origin (S:=S.inUnits O one_pos) (p.shift O) ?_ b (i:=i) (x:=x) (y:=y)
    ⟨a.mem,a.left,a.right,a.ne⟩ m h ?_ ?_ ?_
  · intro l ml v hv k mk w hw
    rw [Guard.normal_shift,Guard.normal_shift]
    exact c _ ml _ hv _ mk _ hw
  · rw [translated_foot,sub_self]
  · rw [origin p.pt,dist_comm]
    change _ ≤ ρ*(S.d i/1)
    rwa [div_one]
  rw [origin p.pt]
  change _ ≤ ρ*(S.d i/1)
  rwa [div_one]

end
end Voronoi.Pin
