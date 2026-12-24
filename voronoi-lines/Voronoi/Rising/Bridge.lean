import Voronoi.Rising.Scale

/-!
# One intermediate observation between tested steps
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

abbrev twice (l : ℕ) := 2*l+1

def before (r : Fin (n+1)) : Fin (twice n+1) := ⟨2*r.val, by unfold twice; omega⟩
def keep (r : Fin (n+1)) : Fin (twice n+1) := ⟨2*r.val+1, by unfold twice; omega⟩

theorem earlier (r : Fin (n+1)) : before r < keep r := Nat.lt_succ_self _

theorem between {r r' : Fin (n+1)} (lt : r < r') : keep r < before r' := by
  change 2*r.val+1 < 2*r'.val
  omega

/-- Only one pinned contact is needed as an intermediate witness. -/
def Witness (S : Sample R3 χ) (w : Finset S.label → ℝ) (ε K s : ℝ)
    (I : Finset (Finset S.label)) :=
  ∃ i ∈ I, i ∈ S.M ∧ ∃ x ∈ i, ‖S.Q i x‖ ≤ s ∧ s ≤ ε/K/100000*w i

namespace Scale
variable (p : Scale S c ε η J K B₀ w)
include p

theorem adjust (hi : Witness S w ε K s I) (mj : j ∈ S.M) (g : ∀ i ∈ I, gap K*w i ≤ w j)
    (hy : y ∈ j) (v : ‖S.Q j y‖ ≤ s) : s ≤ ε/100000*B₀.size j := by
  obtain ⟨i,a,mi,x,hx,u,e⟩ := hi
  exact p.promote mi mj (g _ a) hx hy u v e

theorem bridge (mi : i ∈ S.M) (mj : j ∈ S.M) (g : gap K*w i ≤ w j)
    (hx : x ∈ i) (hy : y ∈ j) (u : ‖S.Q i x‖ ≤ s) (v : ‖S.Q j y‖ ≤ s)
    (small : s ≤ ε/100000*B₀.size i)
    (middle : Witness S w ε K s I)
    (left : ∀ k ∈ I, gap K*w i ≤ w k) (right : ∀ k ∈ I, gap K*w k ≤ w j) :
    10000000000000000*Stations.reserve B₀ i ≤ B₀.diam j ∧ Stations.Earlier S J B₀ i j := by
  have ep := p.board.setup.pe
  have h : s ≤ ε/100000*w i := by
    rw [p.exactSize _ mi] at small
    exact small.trans (mul_le_mul_of_nonneg_left (p.fit _ mi) (by positivity))
  refine ⟨?_,.inr (p.advance mi mj g hx hy u v h).1⟩
  obtain ⟨k,a,mk,z,hz,t,b⟩ := middle
  have sm : s ≤ ε/100000*w k := by
    linarith only [b,mul_le_mul_of_nonneg_right p.shrink (p.pos mk).le]
  have z₀ := (p.advance mk mj (right _ a) hz hy t v sm).2
  have r := left _ a
  rw [gap] at r
  rw [Stations.reserve,p.exactSize _ mi,p.exactDiam _ mi,p.exactDiam _ mj,max_self]
  apply le_of_mul_le_mul_left _ p.kp
  linarith only [z₀,r,mul_le_mul_of_nonneg_left (p.fit _ mi) p.kp.le]

end Scale

end
end Voronoi.Rising
