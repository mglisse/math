import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic

/-!
# Height control from a pair of monomials

The algebraic part of §4.2 of EXPONENT.md, after the semialgebraic
selection and decomposition. In particular the variation factor
does not depend on the coefficients of a polynomial.
-/

namespace Voronoi.Exponent.Monomials

/-- Two positive numbers agree within a factor K. -/
structure Within (K a b : ℝ) : Prop where
  left : 0 < a
  right : 0 < b
  le : a ≤ K*b
  ge : b ≤ K*a

namespace Within

variable {a b c d K L : ℝ}

theorem symm (h : Within K a b) : Within K b a := ⟨h.right,h.left,h.ge,h.le⟩

theorem mono (h : Within K a b) (kl : K ≤ L) : Within L a b :=
  ⟨h.left,h.right,h.le.trans (mul_le_mul_of_nonneg_right kl h.right.le),
    h.ge.trans (mul_le_mul_of_nonneg_right kl h.left.le)⟩

theorem pos (h : Within K a b) : 0 < K :=
  pos_of_mul_pos_left (h.left.trans_le h.le) h.right.le

theorem mul (h : Within K a b) (g : Within L c d) : Within (K*L) (a*c) (b*d) := by
  refine ⟨mul_pos h.left g.left,mul_pos h.right g.right,?_,?_⟩
  · linarith only [mul_le_mul h.le g.le g.left.le (h.left.le.trans h.le)]
  · linarith only [mul_le_mul h.ge g.ge g.right.le (h.right.le.trans h.ge)]

theorem pow (h : Within K a b) (m : ℕ) : Within (K^m) (a^m) (b^m) := by
  refine ⟨pow_pos h.left _,pow_pos h.right _,?_,?_⟩
  · simpa only [mul_pow] using pow_le_pow_left₀ h.left.le h.le m
  · simpa only [mul_pow] using pow_le_pow_left₀ h.right.le h.ge m

theorem cancel (p : 0 < c) (h : Within K (c*a) (c*b)) : Within K a b := by
  refine ⟨pos_of_mul_pos_right h.left p.le,pos_of_mul_pos_right h.right p.le,?_,?_⟩
  · apply le_of_mul_le_mul_left _ p
    linarith only [h.le]
  · apply le_of_mul_le_mul_left _ p
    linarith only [h.ge]

theorem remove (h : Within K (a*c) (b*d)) (g : Within L c d) : Within (K*L) a b := by
  have q := h.mul g.symm
  have h₀ : a*c*d = (c*d)*a := by ring
  have h₁ : b*d*c = (c*d)*b := by ring
  rw [h₀,h₁] at q
  exact cancel (mul_pos g.left g.right) q

theorem root {m : ℕ} (h : Within K (a^m) (b^m)) (pm : 0 < m)
    (pa : 0 < a) (pb : 0 < b) (one : 1 ≤ K) : Within K a b := by
  have pk : 0 < K := zero_lt_one.trans_le one
  have hK : K ≤ K^m := by simpa using pow_le_pow_right₀ one pm
  have hh := h.mono hK
  refine ⟨pa,pb,?_,?_⟩
  · by_contra! hgt
    have q := pow_lt_pow_left₀ hgt (mul_pos pk pb).le pm.ne'
    rw [mul_pow] at q
    exact hh.le.not_gt q
  · by_contra! hgt
    have q := pow_lt_pow_left₀ hgt (mul_pos pk pa).le pm.ne'
    rw [mul_pow] at q
    exact hh.ge.not_gt q

theorem powers {m n : ℕ}
    (h : Within K (a^m*b^n) (b^m*a^n)) (mn : m ≠ n)
    (pa : 0 < a) (pb : 0 < b) (one : 1 ≤ K) : Within K a b := by
  rcases mn.lt_or_gt with lt|gt
  · obtain ⟨k,pk,rfl⟩ := Nat.exists_eq_add_of_lt lt
    have q := h.symm
    rw [pow_add,pow_add,pow_add,pow_add] at q
    apply root (m:=k+1) _ (by omega) pa pb one
    apply cancel (mul_pos (pow_pos pa m) (pow_pos pb m))
    convert q using 1 <;> ring
  · obtain ⟨k,pk,rfl⟩ := Nat.exists_eq_add_of_lt gt
    rw [pow_add,pow_add,pow_add,pow_add] at h
    apply root (m:=k+1) _ (by omega) pa pb one
    apply cancel (mul_pos (pow_pos pa n) (pow_pos pb n))
    convert h using 1 <;> ring

end Within

/-- A nonzero bivariate monomial, storing the coefficient magnitude. -/
structure Term where
  c : ℝ
  pos : 0 < c
  i : ℕ
  j : ℕ

noncomputable def Term.value (m : Term) (t y : ℝ) : ℝ := m.c * t^m.i * y^m.j

variable {m n : Term} {t u y z K A : ℝ}

theorem cancel_coeff (h : Within K (m.value t y) (n.value t y))
    (g : Within K (m.value u z) (n.value u z)) :
    Within (K*K) ((y^m.j*z^n.j)*(t^m.i*u^n.i)) ((z^m.j*y^n.j)*(u^m.i*t^n.i)) := by
  apply Within.cancel (mul_pos m.pos n.pos)
  convert h.mul g.symm using 1 <;> unfold Term.value <;> ring

/-- If vertical powers agree, the horizontal interval has bounded
ratio. The two exponent vectors are required to be distinct. -/
theorem horizontal (h : Within K (m.value t y) (n.value t y))
    (g : Within K (m.value u z) (n.value u z))
    (pt : 0 < t) (pu : 0 < u) (py : 0 < y) (pz : 0 < z)
    (one : 1 ≤ K) (diff : m.i ≠ n.i) (eq : m.j = n.j) :
    Within (K*K) t u := by
  have b := cancel_coeff h g
  rw [eq,mul_comm (z^n.j) (y^n.j)] at b
  exact (Within.cancel (mul_pos (pow_pos py _) (pow_pos pz _)) b).powers diff pt pu
    (one_le_mul_of_one_le_of_one_le one one)

/-- Uniform variation bound, with no coefficient in the factor. -/
theorem variation {D : ℕ} (h : Within K (m.value t y) (n.value t y))
    (g : Within K (m.value u z) (n.value u z)) (tw : Within A t u)
    (py : 0 < y) (pz : 0 < z) (one : 1 ≤ K) (a : 1 ≤ A)
    (diff : m.j ≠ n.j) (mi : m.i ≤ D) (ni : n.i ≤ D) :
    Within (K*K*(A^D*A^D)) y z := by
  have i := (tw.pow m.i).mono (pow_le_pow_right₀ a mi)
  have j := (tw.symm.pow n.i).mono (pow_le_pow_right₀ a ni)
  have w := (cancel_coeff h g).remove (i.mul j)
  exact w.powers diff py pz (one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le one one)
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ a) (one_le_pow₀ a)))

/-- A fixed pair comparable throughout a wide interval necessarily
has different vertical powers. -/
theorem wide_interval {D : ℕ} {u₀ u₁ : ℝ} {Y : ℝ → ℝ}
    (interval : 0 < u₀) (gap : K*K*u₀ < u₁) (one : 1 ≤ K)
    (sel : ∀ t ∈ Set.Icc u₀ u₁, 0 < Y t ∧ Within K (m.value t (Y t)) (n.value t (Y t)))
    (diff : m.i ≠ n.i ∨ m.j ≠ n.j) (mi : m.i ≤ D) (ni : n.i ≤ D)
    (ht : t ∈ Set.Icc u₀ u₁) (hu : u ∈ Set.Icc u₀ u₁) (tw : Within A t u) (a : 1 ≤ A) :
    Within (K*K*(A^D*A^D)) (Y t) (Y u) := by
  have lt := ht.1.trans ht.2
  obtain ⟨pt,h⟩ := sel _ ht
  obtain ⟨pu,g⟩ := sel _ hu
  apply variation h g tw pt pu one a _ mi ni
  intro eq
  have d := diff.resolve_right (not_not.mpr eq)
  obtain ⟨p₀,s₀⟩ := sel u₀ ⟨le_rfl,lt⟩
  obtain ⟨p₁,s₁⟩ := sel u₁ ⟨lt,le_rfl⟩
  exact gap.not_ge (horizontal s₀ s₁ interval (interval.trans_le lt) p₀ p₁ one d eq).ge

/-- At a zero, at least two distinct nonzero summands have comparable
magnitude. This is purely a finite sum estimate. -/
theorem two_terms {ι : Type*} {V : Finset ι} (nonempty : V.Nonempty)
    {F : ι → ℝ} (nonzero : ∀ i ∈ V, F i ≠ 0) (zero : ∑ i ∈ V, F i = 0) :
    ∃ i ∈ V, ∃ j ∈ V, i ≠ j ∧ Within (V.card : ℝ) |F i| |F j| := by
  classical
  obtain ⟨i,hi,maxi⟩ := V.exists_max_image (fun u => |F u|) nonempty
  have rest : ∑ j ∈ V.erase i, F j = - F i := by
    linarith only [Finset.add_sum_erase V F hi,zero]
  have ne : (V.erase i).Nonempty := by
    by_contra hn
    rw [Finset.not_nonempty_iff_eq_empty.mp hn,Finset.sum_empty] at rest
    exact nonzero _ hi (by linarith)
  obtain ⟨j,hj,maxj⟩ := (V.erase i).exists_max_image (fun u => |F u|) ne
  have inj := (Finset.mem_erase.mp hj).1.symm
  have vj := (Finset.mem_erase.mp hj).2
  have one : (1:ℝ) ≤ V.card := by exact_mod_cast Finset.card_pos.mpr nonempty
  have pj := abs_pos.mpr (nonzero _ vj)
  have pi := abs_pos.mpr (nonzero _ hi)
  refine ⟨i,hi,j,vj,inj,pi,pj,?_,(maxi _ vj).trans (le_mul_of_one_le_left pi.le one)⟩
  have a := Finset.abs_sum_le_sum_abs F (V.erase i)
  rw [rest,abs_neg] at a
  calc
    _ ≤ ∑ u ∈ V.erase i, |F u| := a
    _ ≤ ∑ _u ∈ V.erase i, |F j| := Finset.sum_le_sum maxj
    _ = ((V.erase i).card : ℝ) * |F j| := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
        (Finset.card_le_card (Finset.erase_subset i V))) pj.le

/-- At each positive root of a polynomial in collected form, a
single pair of distinct powers can be used after partitioning by
the pair chosen. -/
theorem root_pair {ι : Type*} {V : Finset ι} (nonempty : V.Nonempty)
    (F : ι → Term) (sgn : ι → ℝ) (unit : ∀ i ∈ V, |sgn i| = 1)
    (distinct : ∀ i ∈ V, ∀ j ∈ V, i ≠ j → (F i).i ≠ (F j).i ∨ (F i).j ≠ (F j).j)
    (pt : 0 < t) (py : 0 < y)
    (zero : ∑ i ∈ V, sgn i * (F i).value t y = 0) :
    ∃ i ∈ V, ∃ j ∈ V, ((F i).i ≠ (F j).i ∨ (F i).j ≠ (F j).j) ∧
      Within (V.card : ℝ) ((F i).value t y) ((F j).value t y) := by
  have p (i : ι) : 0 < (F i).value t y :=
    mul_pos (mul_pos (F i).pos (pow_pos pt _)) (pow_pos py _)
  have h (i : ι) (hi : i ∈ V) : |sgn i * (F i).value t y| = (F i).value t y := by
    rw [abs_mul,unit i hi,one_mul,abs_of_pos (p i)]
  obtain ⟨i,hi,j,hj,diff,w⟩ := two_terms nonempty
    (F:=fun i => sgn i * (F i).value t y)
    (fun i hi => abs_pos.mp ((p i).trans_eq (h i hi).symm)) zero
  rw [h i hi,h j hj] at w
  exact ⟨i,hi,j,hj,distinct i hi j hj diff,w⟩

end Voronoi.Exponent.Monomials
