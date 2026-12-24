import Voronoi.Rails.End

/-!
# Comparing observations at nearby cells
-/

namespace Voronoi.Rails

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {a t : Finset S.label → ℝ}
open Breadth Paths
open Precision
variable {b₀' : Finset S.label → ℕ} {r₀ s₀ : ℕ} {T₀ U₀ : Finset S.label}
open ShortPairs
variable {b : Finset S.label → ℕ}
variable {f : Frame R3} {s₁ : Bool}
open Midpoints
variable {o : Bool}
variable {A₀ A₁ B₀ B₁ C₀ C₁ : ℝ} {Y₀ Y₁ : R3}
open Powers

def Same (S : Sample R3 χ) (a : Finset S.label → ℝ)
    (i j : Finset S.label) (x : S.label) :=
  ∃ f s, Stations.Caps S f ∧ Sign S a f i x s ∧ Sign S a f j x s

theorem Same.symm (p : Same S a i j x) : Same S a j i x := by
  obtain ⟨f,s,h,b,d⟩ := p
  exact ⟨f,s,h,d,b⟩

namespace Seen
variable (p : Seen S a t i x y A O ρ) (q : Seen S a t j x v B O ρ)
include p

theorem view (g : A ≤ C) (h : 3 ≤ n) (l : ρ ≤ C*τ) (r : τ ≤ C*ρ) :
    View S a i x y (C^n*τ) (C^(n+4)) := by
  have b := p.pos.trans_le g
  have u : 0 < τ := pos_of_mul_pos_right (p.atCell.pos.trans_le l) b.le
  refine ⟨p.hit,?_,?_,?_⟩
  · have x := (p.down.grow p.pos.le g p.atCell.pos.le).trans b.le (ScaleLe.start l)
    exact x.step (p.one.trans g) h u.le
  · rw [show n+4 = n+(1+3) from rfl,pow_add,mul_assoc]
    exact mul_le_mul_of_nonneg_left ((ScaleLe.start r).trans b.le
      (p.wide.grow p.pos.le g p.ph.le)) (pow_nonneg b.le _)
  rw [show n+4 = n+(1+3) from rfl,pow_add,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((ScaleLe.start r).trans b.le
    (p.reach.grow p.pos.le g p.pl.le)) (pow_nonneg b.le _)

theorem own (g : A ≤ C) (h : 3 ≤ n) :
    View S a i x y (C^n*ρ) (C^(n+4)) :=
  p.view g h (le_mul_of_one_le_left p.atCell.pos.le (p.one.trans g))
    (le_mul_of_one_le_left p.atCell.pos.le (p.one.trans g))

theorem error (h : n ≤ 40) :
    10^13*(A^(n+4))^2*width S i x y ≤ length S i x y := by
  have d : 10^13 ≤ A := le_trans (by norm_num) p.big
  have w : 0 ≤ width S i x y := le_max_of_le_left (norm_nonneg _)
  apply le_of_mul_le_mul_left _ p.pos
  refine le_trans ?_ (p.thin.trans p.real)
  rw [← mul_assoc,← mul_assoc,← pow_mul]
  apply mul_le_mul_of_nonneg_right _ w
  have u : 10^13*A ≤ A^2 := by rw [sq]; exact mul_le_mul_of_nonneg_right d p.pos.le
  rw [mul_comm A]
  exact (mul_le_mul_of_nonneg_right u (pow_nonneg p.pos.le _)).trans
    (by rw [← pow_add]; exact pow_le_pow_right₀ p.one (by omega))

include q
theorem move (g : A ≤ C) :
    10*‖S.Q j x-S.Q i x‖ ≤ C^3*ρ := by
  rw [← dist_eq_norm]
  have z : 1000 ≤ C^3 := (show (1000:ℝ) ≤ C by linarith only [g,p.big]).trans
    (le_self_pow₀ (p.one.trans g) (by decide : (3:ℕ) ≠ 0))
  linarith only [p.near,q.near,dist_triangle_left (S.Q j x) (S.Q i x) O,
    mul_le_mul_of_nonneg_right z p.atCell.pos.le]

theorem pair (g : B ≤ A) (s : Same S a i j x) :
    Rungs.Pair S a i j x y v (A^3*ρ) (A^7) :=
  ⟨p.own le_rfl (n:=3) le_rfl,q.own g (n:=3) le_rfl,
    p.move q le_rfl,s,p.aligned,p.error (n:=3) (by decide)⟩

theorem advance (g : B ≤ A) (s : Same S a i j x) : ScaleLe A 8 (S.r j) (S.r i) := by
  have b := (p.pair q g s).bound
  have z : 64 ≤ A := le_trans (by norm_num) p.big
  rw [ScaleLe,pow_succ']
  exact b.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right z (pow_nonneg p.pos.le _)) p.pr.le)

end Seen

end
end Voronoi.Rails
