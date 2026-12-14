import Voronoi.Rate.Interpolation
import Voronoi.Exponent.Monomials

/-!
# A large motion forces comparable powers of the argument
-/

namespace Voronoi.Rate

open RealAlgebra Polynomial Finset Filter Set
open scoped Classical Topology

variable {I J R S : Type*} [CommRing R] [CommRing S]
variable {A B : Type 1} {W : Type} [TopologicalSpace W]
variable {n m k : ℕ} {a b c d t x y z : ℝ}


open Exponent.Monomials

variable {K p u v r : ℝ} {Y : ℝ → ℝ} {V : Finset ℕ}

noncomputable def scaleFactor (s n : ℕ) (K p : ℝ) :=
  amp K p n * ((s:ℝ)+1)

theorem scale_one (kn : 1 ≤ K) (pp : 1 ≤ p) (pn : 1 ≤ n) :
    1 ≤ scaleFactor m n K p :=
  one_le_mul_of_one_le_of_one_le (amp_one kn pp pn) (by simp)

noncomputable def magnitude (H : ℕ → ℝ) (i : ℕ) (t : ℝ) := H i * t^i

theorem compare_other {H F : ℕ → ℝ} {i : ℕ} {a : ℝ}
    (hi : i ∈ V) (pos : 0 < H i) (large : 1 ≤ a)
    (dom : ∀ j ∈ V, H j ≤ H i)
    (bnd : ∀ j ∈ V, |F j| ≤ H j) (zero : ∑ j ∈ V, F j = 0)
    (near : H i ≤ a*|F i|) :
    ∃ j ∈ V, i ≠ j ∧ Within (a * ((V.card:ℝ)+1)) (H i) (H j) := by
  have rest : ∑ j ∈ V.erase i, F j = -F i := by
    linarith only [Finset.add_sum_erase V F hi,zero]
  have ne : (V.erase i).Nonempty := by
    by_contra hn
    rw [Finset.not_nonempty_iff_eq_empty.mp hn,Finset.sum_empty] at rest
    have e : F i = 0 := by linarith
    rw [e,abs_zero,mul_zero] at near
    exact pos.not_ge near
  obtain ⟨j,hj,mx⟩ := (V.erase i).exists_max_image H ne
  obtain ⟨neq,mem⟩ := Finset.mem_erase.mp hj
  have pn := zero_lt_one.trans_le large
  have b := Finset.abs_sum_le_sum_abs F (V.erase i)
  rw [rest,abs_neg] at b
  have s := b.trans (Finset.sum_le_sum (g:=fun _ => H j)
    (fun l hl => (bnd l (Finset.mem_erase.mp hl).2).trans (mx l hl)))
  rw [sum_const,nsmul_eq_mul] at s
  have r : |F i| ≤ ((V.card:ℝ)+1)*H j :=
    s.trans (mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr Finset.card_erase_le).trans
      (le_add_of_nonneg_right zero_le_one)) ((abs_nonneg _).trans (bnd j mem)))
  have cmp := near.trans (mul_le_mul_of_nonneg_left r pn.le)
  rw [← mul_assoc] at cmp
  have l : 1 ≤ a*((V.card:ℝ)+1) := one_le_mul_of_one_le_of_one_le large (by simp)
  have pj := pos_of_mul_pos_right (pos.trans_le cmp) (zero_le_one.trans l)
  exact ⟨j,mem,neq.symm,pos,pj,cmp,(dom _ mem).trans (le_mul_of_one_le_left pos.le l)⟩

theorem power_pair {H : ℕ → ℝ} {Q : ℕ → ℝ[X]}
    (deg : ∀ i ∈ V, (Q i).degree < n)
    (pn : 1 ≤ n) (kn : 1 ≤ K) (pp : 1 ≤ p)
    (range : ∀ t ∈ Icc u v, |Y t| ≤ K) (h : ContinuousOn Y (Icc u v))
    (pu : 0 < u) (hx : x ∈ Icc u v) (hy : y ∈ Icc u v) (gap : 1 / p ≤ |Y x - Y y|)
    (zero : ∀ t ∈ Icc u v, ∑ i ∈ V, (Q i).eval (Y t) * t^i = 0)
    (large : ∃ i ∈ V, 0 < H i)
    (bound : ∀ i ∈ V, ∀ z, |z| ≤ K → |(Q i).eval z| ≤ H i)
    (att : ∀ i ∈ V, ∃ z, |z| ≤ K ∧ H i = |(Q i).eval z|) :
    ∃ i ∈ V, ∃ j ∈ V, i ≠ j ∧ ∃ t ∈ Icc u v,
      Within (scaleFactor V.card n K p) (magnitude H i t) (magnitude H j t) := by
  obtain ⟨l,hl,pl⟩ := large
  obtain ⟨i,hi,mx⟩ := V.exists_max_image (fun k => magnitude H k x) ⟨l,hl⟩
  have px := pu.trans_le hx.1
  have pi : 0 < H i := pos_of_mul_pos_left
    ((mul_pos pl (pow_pos px _)).trans_le (mx l hl)) (pow_pos px _).le
  have pos (t : ℝ) (ht : t ∈ Icc u v) : 0 < magnitude H i t :=
    mul_pos pi (pow_pos (pu.trans_le ht.1) _)
  have fac : 1 ≤ scaleFactor V.card n K p := scale_one kn pp pn
  refine ⟨i,hi,?_⟩
  by_cases dom : ∀ t ∈ Icc u v, ∀ j ∈ V, magnitude H j t ≤ magnitude H i t
  · obtain ⟨z,hz,val⟩ := att i hi
    obtain ⟨t,ht,good⟩ := sample (Q i) (deg i hi) pn kn pp hz range h hx hy gap
    have pt := pu.trans_le ht.1
    have b (j) (hj : j ∈ V) : |(Q j).eval (Y t) * t^j| ≤ magnitude H j t := by
      rw [abs_mul,abs_of_pos (pow_pos pt _)]
      exact mul_le_mul_of_nonneg_right (bound j hj _ (range t ht)) (pow_pos pt _).le
    obtain ⟨j,hj,d,w⟩ := compare_other hi (pos t ht) (amp_one kn pp pn)
      (dom t ht) b (zero t ht) (by
        unfold magnitude
        rw [val,abs_mul,abs_of_pos (pow_pos pt _),← mul_assoc]
        exact mul_le_mul_of_nonneg_right good (pow_pos pt _).le)
    exact ⟨j,hj,d,t,ht,w⟩
  · push Not at dom
    obtain ⟨t,ht,j,hj,d⟩ := dom
    have cont (k) : ContinuousOn (magnitude H k) (Icc u v) := by unfold magnitude; fun_prop
    obtain ⟨w,hw,eq⟩ := isPreconnected_Icc.intermediate_value₂ hx ht (cont j) (cont i)
      (mx j hj) d.le
    have r := pos w hw
    have l := le_mul_of_one_le_left r.le fac
    refine ⟨j,hj,fun e => ?_,w,hw,?_⟩
    · subst j
      exact lt_irrefl _ d
    · rw [eq]
      exact ⟨r,r,l,l⟩


end Voronoi.Rate
