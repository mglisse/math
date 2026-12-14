import Voronoi.Rate.Compare

/-!
# Avoiding a bounded family of power comparisons
-/

namespace Voronoi.Rate

open RealAlgebra Polynomial Finset Filter Set
open scoped Classical Topology

variable {I J R S : Type*} [CommRing R] [CommRing S]
variable {A B : Type 1} {W : Type} [TopologicalSpace W]
variable {n m k : ℕ} {a b c d t x y z : ℝ}


open Exponent.Monomials

variable {K L p u v r : ℝ} {Y : ℝ → ℝ} {V : Finset ℕ}
variable {C D : Finset ℝ}

/-- The interval misses the specified cuts even after expanding in
both directions by a factor of R. -/
def Safe (C : Finset ℝ) (R u v : ℝ) :=
  ∀ t ∈ Icc u v, ∀ w ∈ C, ¬ Within R t w

theorem Safe.mono (h : Safe C K u v) (sub : D ⊆ C) (le : L ≤ K) :
    Safe D L u v := fun t ht w hw e => h t ht w (sub hw) (e.mono le)

theorem Safe.clear (h : Safe C K u v) (pu : 0 < u) (one : 1 ≤ K) :
    ∀ t ∈ Icc u v, t ∉ C := by
  intro t ht mem
  have p := pu.trans_le ht.1
  have a := le_mul_of_one_le_left p.le one
  exact h _ ht _ mem ⟨p,p,a,a⟩

theorem constant_power (c : ℝ) : ∃ k : ℕ, ∀ p : ℝ, 2 ≤ p → c ≤ p^k := by
  obtain ⟨k,h⟩ := pow_unbounded_of_one_lt c (show (1:ℝ) < 2 by norm_num)
  exact ⟨k,fun _ hp => h.le.trans (pow_le_pow_left₀ (by norm_num) hp k)⟩

theorem scale_bound (K : ℝ) (m n : ℕ) :
    ∃ k : ℕ, ∀ p : ℝ, 2 ≤ p → scaleFactor m n K p * scaleFactor m n K p ≤ p^k := by
  obtain ⟨k,h⟩ := constant_power (scaleFactor m n K 1 * scaleFactor m n K 1)
  refine ⟨k+(n+n),fun p hp => ?_⟩
  have e : scaleFactor m n K p = scaleFactor m n K 1 * p^n := by
    unfold scaleFactor amp
    rw [show p*n*(2*K) = (1*n*(2*K))*p by ring,mul_pow]
    ring
  rw [e,pow_add,pow_add]
  have z : 0 ≤ p := by linarith
  convert mul_le_mul_of_nonneg_right (h p hp) (show 0 ≤ p^n*p^n by positivity) using 1
  ring

theorem power_cuts (V : Finset ℕ) (H : ℕ → ℝ) (one : 1 ≤ K) :
    ∃ C : Finset ℝ, C.card ≤ V.card^2 ∧
    ∀ i ∈ V, ∀ j ∈ V, i ≠ j → ∀ t, 0 < t →
      Within K (magnitude H i t) (magnitude H j t) →
      ∃ w ∈ C, Within (K*K) t w := by
  let R (i j : ℕ) (t : ℝ) := 0 < t ∧ Within K (magnitude H i t) (magnitude H j t)
  have pick (i j) : ∃ z, (∃ t, R i j t) → R i j z := by
    by_cases h : ∃ t, R i j t
    · exact ⟨h.choose,fun _ => h.choose_spec⟩
    · exact ⟨0,fun e => (h e).elim⟩
  choose z spec using pick
  refine ⟨(V ×ˢ V).image (fun a => z a.1 a.2),card_image_le.trans (by
    rw [card_product,sq]),?_⟩
  intro i hi j hj d t pt cmp
  obtain ⟨pw,b⟩ := spec i j ⟨t,pt,cmp⟩
  have pi := pos_of_mul_pos_left cmp.left (pow_pos pt _).le
  have pj := pos_of_mul_pos_left cmp.right (pow_pos pt _).le
  refine ⟨z i j,mem_image.mpr ⟨(i,j),Finset.mem_product.mpr ⟨hi,hj⟩,rfl⟩,?_⟩
  apply Within.powers (m:=i) (n:=j) _ d pt pw (one_le_mul_of_one_le_of_one_le one one)
  apply Within.cancel (mul_pos pi pj)
  convert cmp.mul b.symm using 1 <;> unfold magnitude <;> ring

/-- All cuts from a list of tests can use the same padding exponent.
The number of cuts adds when the individual test lists are combined. -/
theorem merge_cuts (V : Finset I) (C : I → Finset ℝ) (l : I → ℕ) :
    ∃ D : Finset ℝ, D.card ≤ ∑ i ∈ V, (C i).card ∧
      ∀ p : ℝ, 1 ≤ p → ∀ u v, Safe D (p^(V.sup l)) u v →
        ∀ i ∈ V, Safe (C i) (p^(l i)) u v := by
  refine ⟨V.biUnion C,card_biUnion_le,?_⟩
  intro p hp u v e i hi
  exact e.mono (fun _ hw => mem_biUnion.mpr ⟨i,hi,hw⟩)
    (pow_le_pow_right₀ hp (Finset.le_sup hi))


end Voronoi.Rate
