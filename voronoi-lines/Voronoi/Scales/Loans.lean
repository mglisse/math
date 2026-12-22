import Voronoi.Scales.Cloud

/-!
# Enlarging the three lengths together
-/

namespace Voronoi.Scales

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v : S.label}
variable {N O Z T X Y U V Q W : R3} {b d r s c θ τ ε δ σ h A B C D E H K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {w : Finset S.label → ℝ}
variable {f : ℕ → ℕ}
variable {N₀ : ℕ}
variable {z z' : S.label}
open Breadth
variable {a : ℝ → ℝ} {t : Finset S.label → ℝ} {A₀ : Finset R3} {g : Frame K A₀}
variable {m l₀' : ℕ}

open Bundle (stretch)

def meshSize (η : ℝ) := η/1000000000000

def Jump (η B C : ℝ) := 2048*B < meshSize η*C

theorem fine (p : Setup c ε η J) : Setup c (ε/100000) (η/100000) J :=
  ⟨p.pos,p.tiny,by linarith only [p.pe],by linarith only [p.pe,p.small],
    by linarith only [p.ph],by linarith only [p.mesh],p.band⟩

/-- At each contact one may use a nearby contact on the larger sphere.
Its direction supplies the axis of the transverse measurement. -/
structure Loan (S : Sample R3 χ) (η b D : ℝ) (i j : Finset S.label) : Prop where
  mem : j ∈ S.M
  band : Guard.band S j = Guard.band S i
  size : S.d j = D
  either : S.d i = D ∨ S.d i ≤ (η/100000)*D
  close : ∀ x ∈ i, ∃ z ∈ j, ‖(S.L z).u-(S.L x).u‖ ≤ 65536*b ∧
    dist (stretch (S.L z).u (32*b) (S.Q i x)) (stretch (S.L z).u (32*b) (S.Q j z)) ≤ η*D ∧
    32*b*S.r i*‖normal S i x-normal S j z‖ ≤ η*D

namespace Prepared
variable (p : Prepared S c τ J g t)

def nominal (t : Finset S.label → ℝ) (i : Finset S.label) := 32769*t i

theorem of_uses (q : Setup c ε η J) (m : i ∈ S.M) (l : j ∈ S.M)
    (b : Guard.band S j = Guard.band S i) (a : Uses p.cloud (nominal t) (meshSize η) i j) :
    t i ≤ t j ∧ Loan S η (g.a (t j)) (diam g.a (t j)) i j := by
  have v := p.pos _ m
  have w := p.pos _ l
  have pa := g.law.pos w
  have he := q.ph
  rcases a with rfl|⟨d,y,hy,u⟩
  · have e := p.size _ l
    have r := mul_pos he (g.law.width w)
    refine ⟨le_rfl,l,b,e,Or.inl e,fun x hx => ⟨x,hx,?_⟩⟩
    rw [sub_self,norm_zero,dist_self,sub_self,norm_zero,mul_zero]
    exact ⟨by positivity,r.le,r.le⟩
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
  unfold nominal meshSize at d
  have h : t i ≤ t j := by linarith only [d,w,mul_le_mul_of_nonneg_right q.hc w.le]
  refine ⟨h,l,b,p.size _ l,Or.inr ?_,?_⟩
  · rw [p.size _ m,diam,diam,← mul_assoc]
    exact mul_le_mul (by linarith only [d,v]) (g.law.mono v h) (g.law.pos v).le (by positivity)
  intro x hx
  have e := u _ (mem_image_of_mem (p.datum i) hx)
  rw [dist_comm] at e
  unfold nominal meshSize at e
  obtain ⟨o,a,h,n⟩ := Point.close w e (by
    linarith only [w,mul_le_mul_of_nonneg_right q.hc w.le])
  refine ⟨z,hz,o,?_,?_⟩
  · have pos : 0 < 32*g.a (t j) := by positivity
    rw [dist_comm,Bundle.measured pos,max_le_iff,inv_mul_le_iff₀ pos,dist_eq_norm,diam]
    change ‖S.Q j z-S.Q i x‖ ≤ _ at a
    change ‖Height.h (S.L z).u (S.Q j z-S.Q i x)‖ ≤ _ at h
    exact ⟨by linarith only [a,mul_pos he (mul_pos w pa)],
      by linarith only [h,mul_pos he (mul_pos w (mul_pos pa pa))]⟩
  rw [norm_sub_rev,p.normal_gap b.symm] at n
  rw [diam]
  have s := mul_le_mul_of_nonneg_right (radius_ends m).2
    (norm_nonneg (normal S i x-normal S j z))
  linarith only [mul_le_mul_of_nonneg_left n pa.le,mul_le_mul_of_nonneg_left s pa.le,
    mul_pos he (mul_pos w pa)]

end Prepared

end
end Voronoi.Scales
