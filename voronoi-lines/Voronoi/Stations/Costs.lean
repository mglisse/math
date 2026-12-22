import Voronoi.Stations.Link

/-!
# The product of transverse distance and angle pays for curvature
-/

namespace Voronoi.Stations

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u z z' x' y' : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {a t h w g : Finset S.label → ℝ}
variable {f : ℕ → ℕ} {root : Finset S.label → Finset S.label}
open Breadth Paths
variable {tag : Keys S n} {axis : Fin n → R3}
variable {b : Frame R3} {B₁ B₂ : Site R3} {D₀ : R3} {α β γ : ℝ}

def Large (r R T d : ℝ) :=
  1000000*r ≤ R ∨ (1000000000*T ≤ r*d ∧ 1000000000*T ≤ R*d)

structure Costs (D r R M d : ℝ) : Prop where
  first : D^2 ≤ 25*r*(M*d)
  last : 10000*D^2 ≤ R*(M*d)

theorem pressure_identity (g : Measurements S a t) (m : k ∈ S.M) :
    t k*(a k*S.d k) = S.d k^2 := by rw [← mul_assoc,← g.size _ m,sq]

theorem paid (pd : 0 < D) (pr : 0 < R) (ph : 0 < H) (nd : 0 ≤ d)
    (wide : H ≤ 8000*M) (e : T*H = D^2)
    (l : 1000000000*T ≤ R*d) :
    10000*D^2 ≤ R*(M*d) := by
  linarith only [e,mul_le_mul_of_nonneg_right l ph.le,
    mul_le_mul_of_nonneg_right wide (mul_nonneg pr.le nd),sq_pos_of_pos pd]

namespace Link
variable (p : Link S i k x z) (v : Probe S k z x (a k*S.d k) W)
include p v

theorem jump (mj : j ∈ S.M) (mx : x ∈ j)
    (small : 10*‖S.Q j x-S.Q i x‖ ≤ S.d k) (big : 1000000*S.r i ≤ S.r j) :
    S.d k^2 ≤ 25*S.r i*(‖(S.L x).residual W‖*‖normal S i x-normal S j x‖) := by
  obtain ⟨y,l,q,d⟩ := v.arm
  let V := (S.L x).residual (S.Q k y)
  have f : S.d k^2 ≤ 20*S.r i*inner ℝ (normal S i x) V := p.arm l q
  have h : S.r j*inner ℝ (normal S j x) V ≤ 3*S.d k^2 :=
    p.later (at_contact p.root l) mj mx small
  have r := S.positive_r _ p.mem
  have b : 1000000*S.r i*inner ℝ (normal S j x) V ≤ 3*S.d k^2 := by
    rcases le_total 0 (inner ℝ (normal S j x) V) with a|a
    · exact (mul_le_mul_of_nonneg_right big a).trans h
    exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) a).trans (by positivity)
  have w := (real_inner_le_norm (normal S i x-normal S j x) V).trans
    (mul_le_mul_of_nonneg_left d (norm_nonneg _))
  rw [inner_sub_left] at w
  linarith only [f,b,mul_le_mul_of_nonneg_left w r.le,sq_nonneg (S.d k)]

theorem costs (g : Measurements S a t) (mj : j ∈ S.M) (mx : x ∈ j)
    (small : 10*‖S.Q j x-S.Q i x‖ ≤ S.d k)
    (big : Large (S.r i) (S.r j) (t k) ‖normal S i x-normal S j x‖) :
    Costs (S.d k) (S.r i) (S.r j) ‖(S.L x).residual W‖ ‖normal S i x-normal S j x‖ := by
  rcases big with h|⟨h,u⟩
  · have l := p.jump v mj mx small h
    refine ⟨l,?_⟩
    linarith only [l,sq_nonneg (S.d k),mul_le_mul_of_nonneg_right h
      (mul_nonneg (norm_nonneg ((S.L x).residual W)) (norm_nonneg (normal S i x-normal S j x)))]
  have d := S.positive_d _ p.root
  have w := mul_pos (g.pa _ p.root) d
  have t₀ := pressure_identity g p.root
  have l := paid d (S.positive_r _ p.mem) w (norm_nonneg _) v.wide t₀ h
  exact ⟨by linarith only [l,sq_nonneg (S.d k)],
    paid d (S.positive_r _ mj) w (norm_nonneg _) v.wide t₀ u⟩

end Link

theorem Costs.magnitude (a : Costs D r R M d) (p : 0 < D)
    (pr : 0 < r) (nd : 0 ≤ d) (l : M ≤ 2*D) : D ≤ 50*r*d := by
  apply le_of_mul_le_mul_left _ p
  linarith only [a.first,mul_le_mul_of_nonneg_right l (mul_nonneg pr.le nd)]

theorem Costs.strong (a : Costs D r R M d) (e : T*H = D^2) (ph : 0 < H)
    (pr : 0 < r) (nd : 0 ≤ d) (l : M ≤ 2*H) : T ≤ 50*r*d := by
  apply le_of_mul_le_mul_left _ ph
  linarith only [a.first,e,mul_le_mul_of_nonneg_right l (mul_nonneg pr.le nd)]

end
end Voronoi.Stations
