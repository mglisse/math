import Voronoi.Exponent.MixedDecomposition

/-!
# Collecting a positive algebraic root into distinct powers
-/

namespace Voronoi.RealAlgebra.Context

open Exponent Set Finset
open scoped Classical

variable {A W R : Type*} [CommRing R] {D : Context A W R}
variable {X Y : A → W → R3} {f g : A → W → ℝ} {F G : A → W → Prop}
variable {n m q l : ℕ}

open Polynomial Monomials

/-- The first index is the power of the dependent variable. -/
abbrev Bivar (A : Type*) := Polynomial (Polynomial (A → ℝ))

namespace Bivar

noncomputable def atoms (p : Bivar A) : Finset (ℕ × ℕ) :=
  p.support ×ˢ (p.support.biUnion (fun j => (p.coeff j).support))

noncomputable def constant (p : Bivar A) (i : ℕ × ℕ) (a : A) :=
  (p.coeff i.1).coeff i.2 a

noncomputable def terms (p : Bivar A) (a : A) :=
  (atoms p).filter (fun i => constant p i a ≠ 0)

noncomputable def term (p : Bivar A) (a : A) (t y : ℝ) (i : ℕ × ℕ) :=
  constant p i a * t^i.2 * y^i.1

theorem up_sum (p : R[X]) (σ : R →+* ℝ) (x : ℝ) :
    up σ x p = ∑ n ∈ p.support, σ (p.coeff n) * x^n := by
  rw [at_real,eval_map,eval₂_eq_sum,Polynomial.sum_def]

theorem expand (p : Bivar A) (a : A) (t y : ℝ) :
    up ((line A).read a t) y p = ∑ i ∈ terms p a, term p a t y i := by
  unfold terms
  rw [Finset.sum_filter_of_ne (by
        intro i _ ne
        exact fun h => ne (by simp [term,h])),atoms,Finset.sum_product,up_sum]
  refine Finset.sum_congr rfl ?_
  intro n hn
  change up (Pi.evalRingHom (fun _ : A => ℝ) a) t (p.coeff n) * y ^ n = _
  rw [up_sum,Finset.sum_mul]
  change ∑ i ∈ (p.coeff n).support, term p a t y (n,i) = _
  refine Finset.sum_subset (fun i hi => mem_biUnion.mpr ⟨n,hn,hi⟩) ?_
  intro i _ hi
  simp [term,constant,Polynomial.notMem_support_iff.mp hi]

theorem some_term (p : Bivar A) (a : A) (t : ℝ) (nz : p.map ((line A).read a t) ≠ 0) :
    (terms p a).Nonempty := by
  by_contra h
  apply nz
  apply Polynomial.funext
  intro y
  rw [← at_real,expand,Finset.not_nonempty_iff_eq_empty.mp h,Finset.sum_empty,eval_zero]

noncomputable def mag (p : Bivar A) (i : ℕ × ℕ) (a : A) (z : ℝ × ℝ) :=
  |constant p i a| * z.1^i.2 * z.2^i.1

theorem balanced (p : Bivar A) (a : A) {t y : ℝ}
    (pt : 0 < t) (py : 0 < y) (nz : p.map ((line A).read a t) ≠ 0)
    (root : up ((line A).read a t) y p = 0) (b : (atoms p).card ≤ m) :
    ∃ i ∈ terms p a, ∃ j ∈ terms p a, i ≠ j ∧
      Within (m:ℝ) (mag p i a (t,y)) (mag p j a (t,y)) := by
  have ne (i) (hi : i ∈ terms p a) : term p a t y i ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mem_filter.mp hi).2 (pow_ne_zero _ pt.ne')) (pow_ne_zero _ py.ne')
  rw [expand] at root
  obtain ⟨i,hi,j,hj,d,w⟩ := two_terms (some_term p a t nz) ne root
  have le : (terms p a).card ≤ m := le_trans (Finset.card_filter_le _ _) b
  have eq (k) : |term p a t y k| = mag p k a (t,y) := by
    simp only [term,mag,abs_mul,abs_of_pos (pow_pos pt _),abs_of_pos (pow_pos py _)]
  rw [eq,eq] at w
  exact ⟨i,hi,j,hj,d,w.mono (Nat.cast_le.mpr le)⟩

end Bivar

end Voronoi.RealAlgebra.Context
