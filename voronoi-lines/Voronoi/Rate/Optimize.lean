import Voronoi.Rate.Growth

/-!
# Choosing the graph parameter as a function of the input size
-/

namespace Voronoi.Rate

open RealAlgebra Polynomial Finset Filter Set
open scoped Classical Topology

variable {I J R S : Type*} [CommRing R] [CommRing S]
variable {A B : Type 1} {W : Type} [TopologicalSpace W]
variable {n m k : ℕ} {a b c d t x y z : ℝ}


variable {u : ℕ → ℝ} {q : ℕ}

theorem power_exp (m : ℕ) : (2:ℝ)^m ≤ Real.exp (m:ℝ) := by
  have t : 2 ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp 1]
  exact (pow_le_pow_left₀ (by norm_num) t m).trans_eq (by rw [← Real.exp_nat_mul,mul_one])

theorem balance (p : Magn u) (R : ℝ) (hr : 0 ≤ R) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ c < 1 ∧ ∀ x : ℝ, 1 ≤ x →
      ∃ q : ℕ, 0 < q ∧
        u q * x^(R/(q:ℝ)) ≤ Real.exp (C*(1+Real.log x)^(1-c)) := by
  obtain ⟨a,⟨k,b⟩,s⟩ := p.majorant
  let c := 1/((k:ℝ)+2)
  have pc : 0 < c := by unfold c; positivity
  have ck : c*((k:ℝ)+2) = 1 := div_mul_cancel₀ _ (by positivity)
  have small : c < 1 := by
    unfold c
    rw [div_lt_iff₀ (by positivity)]
    linarith only [Nat.cast_nonneg (α:=ℝ) k]
  have budget : c*(k:ℝ) ≤ 1-c := by linarith only [pc,ck]
  refine ⟨4^k+R,c,by positivity,pc,small,?_⟩
  intro x hx
  let z := 1+Real.log x
  have one : 1 ≤ z := le_add_of_nonneg_right (Real.log_nonneg hx)
  have pz : 0 < z := zero_lt_one.trans_le one
  let q := ⌈z^c⌉₊
  have y : 1 ≤ z^c := Real.one_le_rpow one pc.le
  have sub : z^c ≤ q := Nat.le_ceil _
  have bound : (q:ℝ)+2 ≤ 4*z^c := by
    linarith only [y,Nat.ceil_lt_add_one (zero_le_one.trans y)]
  have pq : (0:ℝ) < q := zero_lt_one.trans_le (y.trans sub)
  have u₁ : (a q:ℝ) ≤ 4^k*z^(1-c) := by
    have h : (a q:ℝ) ≤ ((q:ℝ)+2)^k := by exact_mod_cast b q
    refine (h.trans (pow_le_pow_left₀ (by positivity) bound k)).trans ?_
    rw [mul_pow,← Real.rpow_mul_natCast pz.le]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le one budget) (by positivity)
  have u₂ : Real.log x * (R/q) ≤ R*z^(1-c) := by
    have a : Real.log x / q ≤ z / z^c :=
      div_le_div₀ pz.le (by unfold z; linarith) (by positivity) sub
    rw [Real.rpow_sub pz,Real.rpow_one]
    exact (by ring : Real.log x * (R/q) = R*(Real.log x/q)).trans_le
      (mul_le_mul_of_nonneg_left a hr)
  refine ⟨q,by exact_mod_cast pq,?_⟩
  rw [Real.rpow_def_of_pos (zero_lt_one.trans_le hx)]
  refine (mul_le_mul_of_nonneg_right ((s q).trans (power_exp _))
    (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,add_mul]
  exact Real.exp_le_exp.mpr (add_le_add u₁ u₂)

end Voronoi.Rate
