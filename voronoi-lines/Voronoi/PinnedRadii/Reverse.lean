import Voronoi.PinnedRadii.Turn
import Voronoi.Chords.Constants

/-!
# Choosing a diameter gap to rule out reversals
-/

namespace Voronoi.PinnedRadii

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder Breadth Paths Bundle Chords Copies
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N T X Y U V W O : R3} {a d m r s c θ τ ε δ σ h t A B C D E H K M R : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {f g : ℕ → ℕ} {w : Finset S.label → ℝ}
variable {β : Type} [Fintype β] {π₀ : β → S.label} {name : S.label → S.label → β}
variable {D L : ℝ}

structure Boost (c B A K R D L : ℝ) : Prop extends Chords.Room c 1 B A K R where
  scale : 1 ≤ L
  factor : 100000000000 ≤ c^3*D
  vol : 100000000000000000*K*B ≤ c^5*D
  lock : 80000*K < c^2*R
  gain : 256*L*D ≤ R

open Filter in
theorem boost (p : 0 < c) (k : c ≤ 1) (l : 1 ≤ L) :
    ∃ B A K R D, Boost c B A K R D L := by
  obtain ⟨B,A,K,a,u,v⟩ := init_sizes p k
  obtain ⟨D,s,t⟩ : ∃ D : ℝ, 100000000000 ≤ c^3*D ∧ 100000000000000000*K*B ≤ c^5*D := by
    apply Eventually.exists (f:=atTop)
    filter_upwards [eventually_ge_atTop (100000000000/c^3),
      eventually_ge_atTop (100000000000000000*K*B/c^5)] with D s t
    rw [mul_comm (c^3),mul_comm (c^5)]
    exact ⟨(div_le_iff₀ (pow_pos p 3)).mp s,(div_le_iff₀ (pow_pos p 5)).mp t⟩
  refine ⟨B,A,K,?_⟩
  apply Eventually.exists (f:=atTop)
  filter_upwards [eventually_ge_atTop (10000000000000000000000000000000000000000*A/c^10),
    eventually_ge_atTop (1000000/(c/2)^2),eventually_gt_atTop (80000*K/c^2),
    eventually_ge_atTop (256*L*D)] with R w e b g
  refine ⟨D,⟨⟨⟨a,u,v,?_⟩,one_pos,le_rfl,?_⟩,l,s,t,?_,g⟩⟩
  · rw [mul_comm (c^10)]
    exact (div_le_iff₀ (pow_pos p 10)).mp w
  · rw [one_mul,mul_comm _ R]
    exact (div_le_iff₀ (pow_pos (half_pos p) 2)).mp e
  rw [mul_comm (c^2)]
  exact (div_lt_iff₀ (pow_pos p 2)).mp b

namespace Boost
variable (b : Boost c B A K R D L)
include b

theorem lt : 0 < L := one_pos.trans_le b.scale

theorem pd' : 0 < D :=
  pos_of_mul_pos_right (lt_of_lt_of_le (by norm_num : (0:ℝ) < 100000000000) b.factor)
    (pow_pos b.pc 3).le

theorem le (p : 0 < a) (q : 0 < d) (g : R*a ≤ d) : a ≤ d :=
  ordered b.pc b.cap p q (b.jump p g)

theorem locked (p : 0 < a) (q : 0 < s) (g : R*a ≤ d) (z : t ≤ 2*K*s)
    (v : c^2*s*d ≤ 40000*t*a) : False := by
  linarith only [v,mul_le_mul_of_nonneg_right z p.le,
    mul_le_mul_of_nonneg_left g (mul_pos (pow_pos b.pc 2) q).le,
    mul_lt_mul_of_pos_right b.lock (mul_pos p q)]

theorem escape (p : 0 < a) (q : 0 < s) (g : R*r ≤ d) (z : t ≤ 1)
    (e : c*a ≤ 1000000000000*s*r) (v : c^2*s*d ≤ 40000*t*a) : False := by
  have j := pow_le_pow_of_le_one b.pc.le b.cap (by decide : 3 ≤ 5)
  linarith only [v,mul_le_mul_of_nonneg_right z p.le,
    mul_le_mul_of_nonneg_left g (mul_pos (pow_pos b.pc 2) q).le,
    mul_le_mul_of_nonneg_left e (mul_pos (pow_pos b.pc 2) b.pr).le,
    mul_le_mul_of_nonneg_right j (mul_pos b.pr p).le,
    mul_le_mul_of_nonneg_right b.jr.2 p.le,p]

end Boost

end
end Voronoi.PinnedRadii
