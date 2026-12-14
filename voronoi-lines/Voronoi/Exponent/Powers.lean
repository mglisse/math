import Voronoi.Exponent.Count
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Absorbing the three losses in the storage estimate

The order of choices matters. Select the graph-size parameter q first,
then allow an arbitrary fixed budget r for branching steps. The small
branching exponent can now be chosen. Only after that are the depth h,
the log power m and the constant C fixed.
-/

namespace Voronoi.Exponent.Count

noncomputable def rootCeil (n q : ℕ) := ⌈(n:ℝ)^(1/(q:ℝ))⌉₊

theorem root_bounds {n q : ℕ} (pn : 1 ≤ n) (pq : 0 < q) :
    1 ≤ rootCeil n q ∧ n ≤ (rootCeil n q)^q ∧
    (rootCeil n q : ℝ) ≤ 2*(n:ℝ)^(1/(q:ℝ)) := by
  have n₁ : (1:ℝ) ≤ n := by exact_mod_cast pn
  have q₁ : (0:ℝ) < q := by exact_mod_cast pq
  have a : 1 ≤ (n:ℝ)^(1/(q:ℝ)) := Real.one_le_rpow n₁ (by positivity)
  have g : 0 < (n:ℝ)^(1/(q:ℝ)) := zero_lt_one.trans_le a
  unfold rootCeil
  refine ⟨Nat.ceil_pos.mpr g,?_,by linarith only [a,Nat.ceil_lt_add_one g.le]⟩
  have p := pow_le_pow_left₀ g.le (Nat.le_ceil _) q
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg n),one_div,inv_mul_cancel₀ q₁.ne',
    Real.rpow_one] at p
  rw [one_div]
  exact_mod_cast p

/-- All fixed powers of one plus the natural logarithm can be paid
from the final arbitrarily small exponent allowance. -/
theorem logs {ε : ℝ} (pos : 0 < ε) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℝ, 1 ≤ n → (1 + Real.log n)^m ≤ C*n^ε := by
  let a := ε/((m:ℝ)+1)
  have pa : 0 < a := by unfold a; positivity
  have budget : a*(m:ℝ) ≤ ε := by
    have e : a*((m:ℝ)+1) = ε := div_mul_cancel₀ _ (by positivity)
    linarith
  refine ⟨(1+1/a)^m,by positivity,?_⟩
  intro n hn
  have pn := zero_lt_one.trans_le hn
  have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos pn a)
  rw [Real.log_rpow pn] at h
  have d : 1 + Real.log n ≤ (1+1/a)*n^a := by
    have e : Real.log n ≤ 1/a*n^a := by
      rw [one_div,← div_eq_inv_mul,le_div_iff₀ pa]
      linarith
    linarith only [e,Real.one_le_rpow hn pa.le]
  have low := add_nonneg zero_le_one (Real.log_nonneg hn)
  have q := pow_le_pow_left₀ low d m
  rw [mul_pow,← Real.rpow_mul_natCast pn.le] at q
  exact q.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn budget)
    (by positivity))

theorem choose_q {ε : ℝ} (pos : 0 < ε) : ∃ q : ℕ, 0 < q ∧ 6/(q:ℝ) < ε/3 := by
  obtain ⟨q,h⟩ := exists_nat_gt (18/ε)
  have pq : (0:ℝ) < q := lt_trans (by positivity) h
  refine ⟨q,by exact_mod_cast pq,?_⟩
  rw [div_lt_iff₀ pq]
  linarith only [(div_lt_iff₀ pos).mp h]

theorem choose_branch {ε : ℝ} (pos : 0 < ε) (r : ℕ) :
    ∃ ν : ℝ, 0 < ν ∧ ν*((r:ℝ)+1) ≤ ε/3 := by
  exact ⟨ε/3 / ((r:ℝ)+1),by positivity,(div_mul_cancel₀ _ (by positivity)).le⟩

/-- One allowance W covers the number of initial classes Z, the
ordinary branching R, ancestor count H and active class count L. -/
theorem numeric_loss {W Y b : ℝ} (pw : 1 ≤ W) (py : 1 ≤ Y)
    {k Z R H L X B : ℕ} (h r : ℕ) (size : k ≤ 2)
    (z : (Z:ℝ) ≤ W) (ord : (R:ℝ)+2 ≤ W) (anc : (H:ℝ) ≤ W) (cls : (L:ℝ) ≤ W)
    (root : (X:ℝ) ≤ 2*Y) (branch : (B:ℝ) ≤ b) :
    (Z:ℝ)*(((R:ℝ)+2)^h*(B:ℝ)^(r+1)*(((k:ℝ)+2)*(H*(L*(4*(8*(X:ℝ))^3))))^k) ≤
      W^(h+5)*b^(r+1)*(4*4*16^3)^2*Y^6 := by
  have K : (k:ℝ)+2 ≤ 4 := by exact_mod_cast (show k+2 ≤ 4 by omega)
  have Wp := zero_lt_one.trans_le pw
  have Yp := zero_lt_one.trans_le py
  have bp := (Nat.cast_nonneg B).trans branch
  have one : 1 ≤ (4:ℝ)*(W*(W*(4*(8*(2*Y))^3))) := by
    have d : 1 ≤ 8*(2*Y) := by linarith
    have p : 1 ≤ (8*(2*Y))^3 := one_le_pow₀ d
    have q : 1 ≤ 4*(8*(2*Y))^3 := by linarith
    have g := one_le_mul_of_one_le_of_one_le pw (one_le_mul_of_one_le_of_one_le pw q)
    linarith
  calc
    _ ≤ W*(W^h*b^(r+1)*(4*(W*(W*(4*(8*(2*Y))^3))))^k) := by gcongr
    _ ≤ W*(W^h*b^(r+1)*(4*(W*(W*(4*(8*(2*Y))^3))))^2) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ one size) (by positivity)) Wp.le
    _ = _ := by rw [pow_add]; ring

/-- All fixed powers are grouped into a single constant. -/
theorem sparse_power {ε ν C : ℝ} {q r : ℕ} (h m : ℕ)
    (ep : 0 < ε) (large : 6/(q:ℝ) ≤ ε/3)
    (small : ν*((r:ℝ)+1) ≤ ε/3) (pc : 1 ≤ C) :
    ∃ D : ℝ, 0 < D ∧ ∀ n : ℕ, 1 ≤ n →
      (C*(1+Real.log (n:ℝ))^m)^(h+5) * (C*(n:ℝ)^ν)^(r+1) *
        (4*4*16^3)^2 * ((n:ℝ)^(1/(q:ℝ)))^6 ≤ D*(n:ℝ)^ε := by
  obtain ⟨A,pa,log_bound⟩ := logs (by positivity : 0 < ε/3) (m*(h+5))
  have cp := zero_lt_one.trans_le pc
  let D := C^(h+5)*C^(r+1)*(4*4*16^3)^2*A
  refine ⟨D,by unfold D; positivity,?_⟩
  intro n hn
  have n₁ : (1:ℝ) ≤ n := by exact_mod_cast hn
  have pn := zero_lt_one.trans_le n₁
  have exp : ε/3 + ν*((r:ℝ)+1) + 1/(q:ℝ)*(6:ℝ) ≤ ε := by
    rw [div_mul_eq_mul_div,one_mul]
    linarith only [large,small]
  have budget := Real.rpow_le_rpow_of_exponent_le n₁ exp
  rw [Real.rpow_add pn,Real.rpow_add pn,
    show (r:ℝ)+1 = ((r+1:ℕ):ℝ) by simp, Real.rpow_mul_natCast pn.le,
    show (6:ℝ) = ((6:ℕ):ℝ) by norm_num,Real.rpow_mul_natCast pn.le] at budget
  rw [mul_pow,mul_pow C,← pow_mul]
  calc
    _ ≤ C^(h+5)*(A*(n:ℝ)^(ε/3))*(C^(r+1)*((n:ℝ)^ν)^(r+1))*
        (4*4*16^3)^2*((n:ℝ)^(1/(q:ℝ)))^6 := by
      have g := log_bound n n₁
      gcongr
    _ = D * ((n:ℝ)^(ε/3)*((n:ℝ)^ν)^(r+1)*((n:ℝ)^(1/(q:ℝ)))^6) := by unfold D; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left budget (by unfold D; positivity)

variable {α ν κ ι : Type*} [DecidableEq α] [DecidableEq ν]

/-- Data output by a storage tree on one class. The allowance Z can
pay for a partition by keeping its largest part. The last three
numerical bounds have the form used in §2. -/
structure Account (α ν κ ι : Type*) [DecidableEq α] [DecidableEq ν]
    (n q r h m : ℕ) (u C : ℝ) where
  V : Finset α
  total : V.card ≤ n
  G : ν → κ → α → α → Prop
  available : ν → α → Finset κ
  pairs : Finset ι
  family : ι → Finset (Copy ν α)
  marks : Finset (Finset α)
  anc : ν → Finset ν
  depth : ν → ℕ
  k : ℕ
  small : k ≤ 2
  Z : ℕ
  H : ℕ
  L : ℕ
  R : ℕ
  B : ℕ
  classes : Classes V G available q L
  branches : 0 < B ∧ (B:ℝ) ≤ C*(n:ℝ)^u
  tree : ∀ i ∈ pairs, Storage.Replicates B R h r (family i)
  ancestors : ∀ v, (anc v).card ≤ H
  cover : ∀ S ∈ marks, S.card = k+2 ∧ ∃ A ⊆ pairs.biUnion family, Stored V G anc depth A S
  logs : let W := C*(1+Real.log (n:ℝ))^m
         (Z:ℝ) ≤ W ∧ (R:ℝ)+2 ≤ W ∧ (H:ℝ) ≤ W ∧ (L:ℝ) ≤ W

universe a v c i

/-- The subpolynomial mark loss (3), conditional on the storage data.
Constants have exactly the indicated order of dependence. -/
theorem subpolynomial {ε : ℝ} (pos : 0 < ε) :
    ∃ q : ℕ, 0 < q ∧ ∀ r : ℕ, ∃ u : ℝ, 0 < u ∧
    ∀ h m : ℕ, ∀ C : ℝ, 1 ≤ C → ∃ D : ℝ, 0 < D ∧
    ∀ n : ℕ, 1 ≤ n → ∀ {α : Type a} {ν : Type v} {κ : Type c} {ι : Type i},
    ∀ [DecidableEq α] [DecidableEq ν] (A : Account α ν κ ι n q r h m u C),
      (A.Z:ℝ) * A.marks.card ≤ A.pairs.card * (D*(n:ℝ)^ε) := by
  obtain ⟨q,pq,large⟩ := choose_q pos
  refine ⟨q,pq,fun r => ?_⟩
  obtain ⟨u,pu,small⟩ := choose_branch pos r
  refine ⟨u,pu,fun h m C pc => ?_⟩
  obtain ⟨D,pD,power⟩ := sparse_power h m pos large.le small pc
  refine ⟨D,pD,?_⟩
  intro n hn α ν κ ι _ _ A
  obtain ⟨px,nx,root⟩ := root_bounds hn pq
  have count := marks A.classes px (A.total.trans nx) A.pairs A.family A.k A.H A.B A.R h r
    A.marks A.branches.1 A.tree A.ancestors A.cover
  have nw : (1:ℝ) ≤ n := by exact_mod_cast hn
  have py : 1 ≤ (n:ℝ)^(1/(q:ℝ)) := Real.one_le_rpow nw (by positivity)
  have w : 1 ≤ C*(1+Real.log (n:ℝ))^m :=
    one_le_mul_of_one_le_of_one_le pc
      (one_le_pow₀ (le_add_of_nonneg_right (Real.log_nonneg nw)))
  obtain ⟨z,ord,anc,cls⟩ := A.logs
  have num := numeric_loss w py h r A.small z ord anc cls root A.branches.2
  have pay := mul_le_mul_of_nonneg_left (num.trans (power n hn))
    (Nat.cast_nonneg A.pairs.card)
  have stored := mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ) |>.mpr count)
    (Nat.cast_nonneg A.Z)
  push_cast at stored
  exact stored.trans (by convert pay using 1; ring)

end Voronoi.Exponent.Count
