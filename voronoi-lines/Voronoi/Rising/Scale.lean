import Voronoi.Rising.Rise

/-!
# Recovering the actual diameter after one skipped step
-/

namespace Voronoi.Rising

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y : S.label}
variable {N O Z X Y U V Q W : R3} {b d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {w : Finset S.label → ℝ}
variable {f : ℕ → ℕ}
variable {N₀ : ℕ}
variable {z z' : S.label}
open Breadth
variable {t a : Finset S.label → ℝ}
variable {m l₀' : ℕ}

open Travel Paths
variable {H₀ ℓ α β γ : ℝ} {w₀ w₁ : Finset S.label → ℝ}
variable {Q₀ : Finset S.label → R3} {B₀ : Stations.Data S.label}
variable {F₀ : Finset (Finset S.label)}

def gap (K : ℝ) := 10000000000000000*K

/-- The spatial order sees w. The station test sees the true diameters. -/
structure Scale (S : Sample R3 χ) (c ε η J K : ℝ) (B : Stations.Data S.label)
    (w : Finset S.label → ℝ) : Prop where
  board : Stations.Board S c ε η J B
  exactSize : ∀ i ∈ S.M, B.size i = S.d i
  exactDiam : ∀ i ∈ S.M, B.diam i = S.d i
  fit : ∀ i ∈ S.M, S.d i ≤ w i
  one : 1 ≤ K
  jump : Jumps S J K w

namespace Scale
variable (p : Scale S c ε η J K B₀ w)
include p

theorem sub (b : I ⊆ S.M) : Scale (S.within I b) c ε η J K B₀ w :=
  ⟨p.board.sub b,fun _ e => p.exactSize _ (b e),fun _ e => p.exactDiam _ (b e),
    fun _ e => p.fit _ (b e),p.one,p.jump.sub b⟩

theorem shift (Z : R3) : Scale (S.inUnits Z one_pos) c ε η J K B₀ w := by
  have d (k) : (S.inUnits Z one_pos).d k = S.d k := div_one _
  exact ⟨p.board.shift Z,fun _ m => (p.exactSize _ m).trans (d _).symm,
    fun _ m => (p.exactDiam _ m).trans (d _).symm,fun _ m => (d _).trans_le (p.fit _ m),
    p.one,p.jump.shift Z⟩

theorem pos (mi : i ∈ S.M) : 0 < w i := (S.positive_d _ mi).trans_le (p.fit _ mi)

theorem kp : 0 < K := zero_lt_one.trans_le p.one

theorem shrink : ε/K ≤ ε := div_le_self p.board.setup.pe.le p.one

theorem advance (mi : i ∈ S.M) (mj : j ∈ S.M) (g : gap K*w i ≤ w j)
    (hx : x ∈ i) (hy : y ∈ j) (u : ‖S.Q i x‖ ≤ s) (v : ‖S.Q j y‖ ≤ s)
    (small : s ≤ ε/100000*w i) : J*S.r i ≤ S.r j ∧ w i ≤ K*S.d j := by
  have h := p.pos mi
  rw [gap,mul_assoc] at g
  refine p.jump _ mi _ mj (by linarith only [g,h,mul_le_mul_of_nonneg_right p.one h.le])
    _ hx _ hy ?_
  rw [dist_eq_norm]
  linarith only [u,v,norm_sub_le (S.Q i x) (S.Q j y),small,h,
    mul_le_mul_of_nonneg_right (p.board.setup.ec.trans p.board.setup.cap) h.le]

theorem promote (mi : i ∈ S.M) (mj : j ∈ S.M) (g : gap K*w i ≤ w j)
    (hx : x ∈ i) (hy : y ∈ j) (u : ‖S.Q i x‖ ≤ s) (v : ‖S.Q j y‖ ≤ s)
    (small : s ≤ ε/K/100000*w i) : s ≤ ε/100000*B₀.size j := by
  have le : s ≤ ε/100000*w i := by
    linarith only [small,mul_le_mul_of_nonneg_right p.shrink (p.pos mi).le]
  have h := (p.advance mi mj g hx hy u v le).2
  rw [p.exactSize _ mj]
  have e : ε/K/100000*(K*S.d j) = ε/100000*S.d j := by
    have := p.kp
    field_simp
  have := p.kp
  have := p.board.setup.pe
  exact small.trans ((mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ ε/K/100000)).trans_eq e)

end Scale

end
end Voronoi.Rising
