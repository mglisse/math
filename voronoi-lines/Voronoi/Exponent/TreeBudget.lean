import Voronoi.Exponent.ExactCount
import Voronoi.Exponent.OrderedRule
import Voronoi.Exponent.SpatialRule
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Choosing depths and branching allowances

Use the same branching bound 2D ceil(n^u)+1 for all stages, and
an ordinary allowance A(1+floor(log₂(n^4))) for graph classes at
a label and for unpaid children at each step. This makes all
dependences in (6) independent of coordinate sizes.
-/

namespace Voronoi.Exponent.Budget

open Finset Count
open scoped Classical

variable {α E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {L : α → Site E} {M : Finset (Finset α)} {k n D A : ℕ} {u K : ℝ}

theorem objects_of_size [Fintype α] (f : ∀ S ∈ M, S.card = k+2)
    (small : k ≤ 2) (size : Fintype.card α ≤ n) (pn : 1 ≤ n) : M.card ≤ n^4 := by
  have sub : M ⊆ powersetCard (k+2) univ :=
    fun S hs => mem_powersetCard.mpr ⟨subset_univ _,f S hs⟩
  have a := card_le_card sub
  rw [card_powersetCard,card_univ] at a
  exact ((a.trans (Nat.choose_le_pow _ _)).trans (Nat.pow_le_pow_left size _)).trans
    (Nat.pow_le_pow_right pn (by omega))

theorem objects [Fintype α] (f : Nearest.Family L M k)
    (small : k ≤ 2) (size : Fintype.card α ≤ n) (pn : 1 ≤ n) : M.card ≤ n^4 :=
  objects_of_size (fun S hs => (f S hs).1) small size pn

noncomputable def factor (n : ℕ) (u : ℝ) := ⌈(n:ℝ)^u⌉₊
noncomputable def depth (u : ℝ) := ⌈4/u⌉₊
noncomputable def branch (n : ℕ) (u : ℝ) (D : ℕ) := 2*D*factor n u+1
def levels (n : ℕ) := Nat.log 2 (n^4)+1

theorem shrink (pn : 1 ≤ n) (pu : 0 < u) : n^4 ≤ (factor n u)^(depth u) := by
  have hn : (1:ℝ) ≤ n := by exact_mod_cast pn
  have up : (4:ℝ) ≤ u*(depth u : ℝ) := by
    rw [mul_comm,← div_le_iff₀ pu]
    exact Nat.le_ceil _
  have power := Real.rpow_le_rpow_of_exponent_le hn up
  rw [show (4:ℝ) = ((4:ℕ):ℝ) by norm_num,Real.rpow_natCast,
    Real.rpow_mul_natCast (Nat.cast_nonneg n)] at power
  have big := power.trans (pow_le_pow_left₀ (by positivity) (Nat.le_ceil _) _)
  unfold factor
  exact_mod_cast big

theorem factor_size (pn : 1 ≤ n) (pu : 0 < u) : 1 ≤ factor n u ∧
    (factor n u:ℝ) ≤ 2*(n:ℝ)^u := by
  have a : (1:ℝ) ≤ n := by exact_mod_cast pn
  have b := Real.one_le_rpow a pu.le
  exact ⟨Nat.ceil_pos.mpr (zero_lt_one.trans_le b),
    by unfold factor; linarith only [b,Nat.ceil_lt_add_one (zero_le_one.trans b)]⟩

theorem branch_size (pn : 1 ≤ n) (pu : 0 < u) (D : ℕ) :
    (branch n u D:ℝ) ≤ (4*D+1)*(n:ℝ)^u := by
  have a : (1:ℝ) ≤ n := by exact_mod_cast pn
  unfold branch
  push_cast
  linarith only [mul_le_mul_of_nonneg_left (factor_size pn pu).2 (Nat.cast_nonneg D),
    Real.one_le_rpow a pu.le]

theorem levels_pos (n : ℕ) : 1 ≤ levels n := Nat.succ_pos _

theorem levels_large (n : ℕ) : n^4 < 2^(levels n) :=
  Nat.lt_pow_succ_log_self (by decide : 1 < 2) _

theorem levels_bound (pn : 1 ≤ n) :
    (levels n:ℝ) ≤ (1+4/Real.log 2)*(1+Real.log (n:ℝ)) := by
  have hn : (1:ℝ) ≤ n := by exact_mod_cast pn
  have a : (2:ℝ)^(Nat.log 2 (n^4)) ≤ (n:ℝ)^4 := by
    exact_mod_cast Nat.pow_log_le_self 2 (show n^4 ≠ 0 by positivity)
  have pl := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have h := Real.log_le_log (by positivity) a
  rw [Real.log_pow,Real.log_pow] at h
  have k : (Nat.log 2 (n^4):ℝ) ≤ 4/Real.log 2 * Real.log (n:ℝ) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ pl]
    simpa using h
  unfold levels
  push_cast
  linarith only [k,Real.log_nonneg hn,show 0 ≤ 4/Real.log 2 by positivity]

theorem gap (pn : 1 ≤ n) (pk : 0 ≤ K) {J : ℕ} (fixed : 16*(K+1) ≤ 2^J) :
    Spatial.gapFactor (n^4)*(2*(K+1)) ≤ 2^(levels n+J) := by
  have h : (1:ℝ) ≤ (n:ℝ)^4 := one_le_pow₀ (by exact_mod_cast pn)
  have b : (n:ℝ)^4 < 2^(levels n) := by exact_mod_cast levels_large n
  unfold Spatial.gapFactor
  push_cast
  rw [pow_add]
  refine le_trans ?_ (mul_le_mul b.le fixed (by positivity) (by positivity))
  linarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ K+1 by positivity)]

theorem allowance (pu : 0 < u) (h A D : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
      Allowance n 1 h (A*levels n) (A*levels n) 256 (branch n u D) u C := by
  let G := 1+4/Real.log 2
  have pl := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have pg : 0 < G := by unfold G; positivity
  let C : ℝ := 256+(h+1)+4*D+(A:ℝ)*G
  have pc : 256 ≤ C := by unfold C; linarith [show 0 ≤ (A:ℝ)*G by positivity]
  refine ⟨C,by linarith,?_⟩
  intro n pn
  have hn : (1:ℝ) ≤ n := by exact_mod_cast pn
  have x := Real.log_nonneg hn
  have cw : C ≤ C*(1+Real.log (n:ℝ)) := le_mul_of_one_le_right
    (by linarith) (by linarith)
  have c1 : 4*(D:ℝ)+1 ≤ C := by
    unfold C
    linarith [show 0 ≤ (A:ℝ)*G by positivity]
  have c2 : (A:ℝ)*G+2 ≤ C := by unfold C; linarith
  have c3 : (h:ℝ)+1 ≤ C := by unfold C; linarith [show 0 ≤ (A:ℝ)*G by positivity]
  have a : (A:ℝ)*(levels n:ℝ)+2 ≤ C*(1+Real.log (n:ℝ)) := by
    have d := mul_le_mul_of_nonneg_right c2 (show 0 ≤ 1+Real.log (n:ℝ) by linarith)
    unfold G at d
    linarith only [d,mul_le_mul_of_nonneg_left (levels_bound pn) (Nat.cast_nonneg A),x]
  refine ⟨⟨Nat.succ_pos _,(branch_size pn pu D).trans
    (mul_le_mul_of_nonneg_right c1 (by positivity))⟩,?_⟩
  dsimp only
  push_cast
  rw [pow_one]
  exact ⟨pc.trans cw,a,c3.trans cw,by linarith only [a]⟩

end Voronoi.Exponent.Budget
