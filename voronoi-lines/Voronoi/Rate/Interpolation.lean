import Voronoi.Rate.Line
import Mathlib.LinearAlgebra.Lagrange

/-!
# Detecting a large polynomial value on any short interval
-/

namespace Voronoi.Rate

open RealAlgebra Polynomial Finset Filter Set
open scoped Classical Topology

variable {I J R S : Type*} [CommRing R] [CommRing S]
variable {A B : Type 1} {W : Type} [TopologicalSpace W]
variable {n m k : ℕ} {a b c d t x y z : ℝ}


variable {K p u v : ℝ} {Y : ℝ → ℝ}

noncomputable def amp (K p : ℝ) (n : ℕ) : ℝ := n * (p*n*(2*K))^n

theorem amp_one (kn : 1 ≤ K) (pp : 1 ≤ p) (pn : 1 ≤ n) : 1 ≤ amp K p n := by
  have hn : (1:ℝ) ≤ n := by exact_mod_cast pn
  exact one_le_mul_of_one_le_of_one_le hn (one_le_pow₀ (one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le pp hn) (by linarith)))

theorem grid_gap (a : ℝ) (pos : 0 < p) (ne : n ≠ m) :
    1 ≤ p * |(a + (n:ℝ)/p) - (a + (m:ℝ)/p)| := by
  have e : (a + (n:ℝ)/p) - (a + (m:ℝ)/p) = ((n:ℝ) - m)/p := by ring
  rw [e,abs_div,abs_of_pos pos,mul_div_cancel₀ _ pos.ne']
  rcases ne.lt_or_gt with lt|lt
  · have h : (n:ℝ)+1 ≤ m := by exact_mod_cast lt
    exact le_trans (by linarith : 1 ≤ -((n:ℝ) - m)) (neg_le_abs _)
  · have h : (m:ℝ)+1 ≤ n := by exact_mod_cast lt
    exact le_trans (by linarith : 1 ≤ (n:ℝ) - m) (le_abs_self _)

theorem interpolate_bound (P : ℝ[X]) (deg : P.degree < n)
    (pn : 1 ≤ n) (kn : 1 ≤ K) (pp : 1 ≤ p) (hz : |z| ≤ K)
    (w : ℕ → ℝ) (small : ∀ i ∈ Finset.range n, |w i| ≤ K)
    (diff : ∀ i j, i ≠ j → 1 ≤ p*n*|w i-w j|) :
    ∃ i ∈ Finset.range n, |P.eval z| ≤ amp K p n * |P.eval (w i)| := by
  let V := Finset.range n
  let B : ℝ := p*n*(2*K)
  have hn : (1:ℝ) ≤ n := by exact_mod_cast pn
  have b : 1 ≤ B := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le pp hn) (by linarith)
  have inj : Set.InjOn w V := by
    intro i _ j _ e
    by_contra h
    have k := diff i j h
    norm_num [e] at k
  have basis (i : ℕ) : |(Lagrange.basis V w i).eval z| ≤ B^n := by
    rw [Lagrange.basis,eval_prod,Finset.abs_prod]
    refine le_trans (Finset.prod_le_prod (fun _ _ => abs_nonneg _) (g:=fun _ => B) ?_) ?_
    · intro j hj
      obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hj
      have h := diff i j ne.symm
      have d : 0 < |w i - w j| := pos_of_mul_pos_right (zero_lt_one.trans_le h)
        (mul_nonneg (zero_le_one.trans pp) (by positivity))
      rw [Lagrange.basisDivisor,eval_mul,eval_C,eval_sub,eval_X,eval_C,abs_mul,abs_inv]
      exact mul_le_mul ((inv_le_iff_one_le_mul₀ d).mpr h) ((abs_sub _ _).trans
        (by linarith only [hz,small _ mem])) (abs_nonneg _)
        (mul_nonneg (zero_le_one.trans pp) (by positivity))
    · rw [prod_const]
      exact pow_le_pow_right₀ b (Finset.card_erase_le.trans (card_range _).le)
  obtain ⟨i,hi,mx⟩ := V.exists_max_image (fun j => |P.eval (w j)|)
    ⟨0,Finset.mem_range.mpr (by omega)⟩
  refine ⟨i,hi,?_⟩
  have eq := Lagrange.eq_interpolate (f:=P) inj (by simpa [V] using deg)
  conv_lhs => rw [eq,Lagrange.interpolate_apply]
  change |(evalRingHom z) _| ≤ _
  rw [map_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
    (g:=fun _ => |P.eval (w i)| * B^n) ?_).trans ?_)
  · intro j hj
    change |eval z _| ≤ _
    rw [eval_mul,eval_C,abs_mul]
    exact mul_le_mul (mx _ hj) (basis _) (abs_nonneg _) (abs_nonneg _)
  · rw [sum_const,card_range,nsmul_eq_mul]
    unfold amp B
    exact le_of_eq (by ring)



theorem sample_interval (P : ℝ[X]) (deg : P.degree < n)
    (pn : 1 ≤ n) (kn : 1 ≤ K) (pp : 1 ≤ p) (hz : |z| ≤ K)
    (range : ∀ t ∈ Icc u v, |Y t| ≤ K) (h : ContinuousOn Y (Icc u v))
    (hx : x ∈ Icc u v) (hy : y ∈ Icc u v) (gap : 1 / p ≤ Y y - Y x) :
    ∃ t ∈ Icc u v, |P.eval z| ≤ amp K p n * |P.eval (Y t)| := by
  let w (i : ℕ) := Y x + i / (p*n)
  have hn : (0:ℝ) < n := by exact_mod_cast pn
  have hp := zero_lt_one.trans_le pp
  have mem (i) (hi : i ∈ Finset.range n) : w i ∈ Y '' Icc u v := by
    refine isPreconnected_Icc.intermediate_value hx hy h ?_
    have le : (i:ℝ) ≤ n := Nat.cast_le.mpr (Finset.mem_range.mp hi).le
    have d : (i:ℝ)/(p*n) ≤ 1/p := by
      rw [div_le_div_iff₀ (by positivity) hp]
      linarith only [mul_le_mul_of_nonneg_left le hp.le]
    exact ⟨le_add_of_nonneg_right (by positivity),by unfold w; linarith⟩
  have small (i) (hi : i ∈ Finset.range n) : |w i| ≤ K := by
    obtain ⟨t,ht,e⟩ := mem i hi
    rw [← e]
    exact range _ ht
  obtain ⟨i,hi,good⟩ := interpolate_bound P deg pn kn pp hz w small
    (fun _ _ d => grid_gap _ (by positivity) d)
  obtain ⟨t,ht,e⟩ := mem i hi
  exact ⟨t,ht,by rwa [e]⟩

theorem sample (P : ℝ[X]) (deg : P.degree < n)
    (pn : 1 ≤ n) (kn : 1 ≤ K) (pp : 1 ≤ p) (hz : |z| ≤ K)
    (range : ∀ t ∈ Icc u v, |Y t| ≤ K) (h : ContinuousOn Y (Icc u v))
    (hx : x ∈ Icc u v) (hy : y ∈ Icc u v) (gap : 1 / p ≤ |Y x - Y y|) :
    ∃ t ∈ Icc u v, |P.eval z| ≤ amp K p n * |P.eval (Y t)| := by
  rw [le_abs] at gap
  rcases gap with g|g
  · exact sample_interval P deg pn kn pp hz range h hy hx g
  · exact sample_interval P deg pn kn pp hz range h hx hy (by linarith)


end Voronoi.Rate
