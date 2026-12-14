import Voronoi.Rate.AllFit

/-!
# Explicit numerical factors in the mark estimate
-/

namespace Voronoi.Rate

open RealAlgebra Polynomial Finset Filter Set
open scoped Classical Topology

variable {I J R S : Type*} [CommRing R] [CommRing S]
variable {A B : Type 1} {W : Type} [TopologicalSpace W]
variable {n m k : ℕ} {a b c d t x y z : ℝ}


open Exponent Exponent.Nearest Exponent.Count
open scoped Classical

variable {q l b j : ℕ} {S : Sample R3} {G : TestGraph S q} {N : R3}
variable {K H p ξ C η δ M R : ℝ} {D : ℕ → ℕ}

open Exponent.Budget

variable {u ε ν : ℝ} {h A D r : ℕ}

noncomputable def scale (h A D : ℕ) : ℝ :=
  256+((h:ℝ)+1)+4*D+(A:ℝ)*(1+4/Real.log 2)

theorem explicit_allowance (pu : 0 < u) (h A D : ℕ) :
    1 ≤ scale h A D ∧ ∀ n : ℕ, 1 ≤ n →
      Allowance n 1 h (A*levels n) (A*levels n) 256 (branch n u D) u (scale h A D) := by
  let G := 1+4/Real.log 2
  have pl := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have pg : 0 < G := by unfold G; positivity
  let C : ℝ := 256+(h+1)+4*D+(A:ℝ)*G
  have pc : 256 ≤ C := by unfold C; linarith [show 0 ≤ (A:ℝ)*G by positivity]
  change 1 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → Allowance n 1 h (A*levels n) (A*levels n) 256
    (branch n u D) u C
  refine ⟨by linarith,?_⟩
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

noncomputable def logFactor (ε : ℝ) (m : ℕ) :=
  (1 + 1/(ε/((m:ℝ)+1)))^m

theorem log_factor (pos : 0 < ε) (m : ℕ) :
    0 < logFactor ε m ∧ ∀ n : ℝ, 1 ≤ n → (1 + Real.log n)^m ≤ logFactor ε m*n^ε := by
  let a := ε/((m:ℝ)+1)
  have pa : 0 < a := by unfold a; positivity
  have budget : a*(m:ℝ) ≤ ε := by
    have e : a*((m:ℝ)+1) = ε := div_mul_cancel₀ _ (by positivity)
    linarith
  unfold logFactor
  refine ⟨by positivity,?_⟩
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

noncomputable def charge (ε C : ℝ) (h r : ℕ) :=
  C^(h+5)*C^(r+1)*(4*4*16^3)^2*logFactor (ε/3) (1*(h+5))

theorem charge_bound (h : ℕ)
    (ep : 0 < ε) (large : 6/(q:ℝ) ≤ ε/3)
    (small : ν*((r:ℝ)+1) ≤ ε/3) (pc : 1 ≤ C) :
    0 < charge ε C h r ∧ ∀ n : ℕ, 1 ≤ n →
      (C*(1+Real.log (n:ℝ))^1)^(h+5) * (C*(n:ℝ)^ν)^(r+1) *
        (4*4*16^3)^2 * ((n:ℝ)^(1/(q:ℝ)))^6 ≤ charge ε C h r*(n:ℝ)^ε := by
  let m := 1
  let A := logFactor (ε/3) (m*(h+5))
  obtain ⟨pa,log_bound⟩ := log_factor (by positivity : 0 < ε/3) (m*(h+5))
  have cp := zero_lt_one.trans_le pc
  let D := C^(h+5)*C^(r+1)*(4*4*16^3)^2*A
  have ap : 0 < A := pa
  refine ⟨show 0 < D by unfold D; positivity,?_⟩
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
  change (C*(1+Real.log (n:ℝ))^m)^(h+5) * (C*(n:ℝ)^ν)^(r+1) *
    (4*4*16^3)^2 * ((n:ℝ)^(1/(q:ℝ)))^6 ≤ D*(n:ℝ)^ε
  rw [mul_pow,mul_pow C,← pow_mul]
  calc
    _ ≤ C^(h+5)*(A*(n:ℝ)^(ε/3))*(C^(r+1)*((n:ℝ)^ν)^(r+1))*
        (4*4*16^3)^2*((n:ℝ)^(1/(q:ℝ)))^6 := by
      have g := log_bound n n₁
      gcongr
    _ = D * ((n:ℝ)^(ε/3)*((n:ℝ)^ν)^(r+1)*((n:ℝ)^(1/(q:ℝ)))^6) := by unfold D; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left budget (by unfold D; positivity)

end Voronoi.Rate
