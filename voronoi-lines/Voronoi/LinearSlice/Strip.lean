import Voronoi.Log.Arms

/-!
# Disjoint crossings of a vertical strip preserve order
-/

namespace Voronoi.LinearSlice

open Set Exponent
open scoped Classical
noncomputable section

variable {A B : Set ℂ} {a b c d x y : ℂ} {p q h z : ℝ}

def strip (A : Set ℂ) (p q : ℝ) :=
  {z ∈ A | p ≤ z.re ∧ z.re ≤ q}

theorem truncate (f : JoinedIn A a b) (l : a.re ≤ p) (w : p < q) (r : q ≤ b.re) :
    ∃ c ∈ A, ∃ d ∈ A, c.re = p ∧ d.re = q ∧ JoinedIn (strip A p q) c d := by
  obtain ⟨d,m,e,t⟩ := Log.Boundary.first_level
    (continuous_const.sub Complex.continuous_re) f
    (sub_nonneg.mpr (l.trans w.le)) (sub_nonpos.mpr r)
  have eq : d.re = q := (sub_eq_zero.mp e).symm
  obtain ⟨c,mc,g,s⟩ := Log.Boundary.first_level
    (Complex.continuous_re.sub continuous_const) t.symm
    (sub_nonneg.mpr (w.le.trans_eq eq.symm)) (sub_nonpos.mpr l)
  refine ⟨c,mc.1,d,m,sub_eq_zero.mp g,eq,s.symm.mono ?_⟩
  exact fun _ h => ⟨h.1.1,sub_nonneg.mp h.2,sub_nonneg.mp h.1.2⟩

/-- On the strip, horizontal segments map to the upper halves
of diamonds. The vertical coordinate sets the radius. -/
def bend (p q : ℝ) (z : ℂ) : ℂ :=
  ⟨(2*z.re-p-q)*Real.exp z.im, (q-p-|2*z.re-p-q|)*Real.exp z.im⟩

theorem bend_cont (p q : ℝ) : Continuous (bend p q) := by
  apply Complex.equivRealProdCLM.symm.continuous.comp
    (f:=fun z : ℂ => ((2*z.re-p-q)*Real.exp z.im, (q-p-|2*z.re-p-q|)*Real.exp z.im))
  fun_prop

theorem radius (p q : ℝ) (z : ℂ) :
    |(bend p q z).re| + (bend p q z).im = (q-p)*Real.exp z.im := by
  simp only [bend,abs_mul,abs_of_pos (Real.exp_pos _)]
  ring

theorem bend_inj (w : p < q) : Function.Injective (bend p q) := by
  intro x y g
  have t := radius p q x
  rw [g,radius] at t
  have e := Real.exp_injective (mul_left_cancel₀ (sub_pos.mpr w).ne' t.symm)
  have f : (2*x.re-p-q)*Real.exp x.im = (2*y.re-p-q)*Real.exp y.im :=
    congrArg Complex.re g
  rw [e] at f
  exact Complex.ext (by linarith only [mul_right_cancel₀ (Real.exp_pos y.im).ne' f]) e

theorem top (A : Set ℂ) (p q : ℝ) (u) (m : u ∈ bend p q '' strip A p q) : 0 ≤ u.im := by
  obtain ⟨v,⟨_,l,r⟩,rfl⟩ := m
  exact mul_nonneg (sub_nonneg.mpr (abs_le.mpr ⟨by linarith,by linarith⟩))
    (Real.exp_pos _).le

theorem left_end (w : p < q) (e : x.re = p) :
    (bend p q x).im = 0 ∧ (bend p q x).re = (p-q)*Real.exp x.im := by
  have a : 2*x.re-p-q = p-q := by linarith
  simp [bend,a,abs_of_neg (sub_neg.mpr w)]

theorem right_end (w : p < q) (e : x.re = q) :
    (bend p q x).im = 0 ∧ (bend p q x).re = (q-p)*Real.exp x.im := by
  have a : 2*x.re-p-q = q-p := by linarith
  simp [bend,a,abs_of_pos (sub_pos.mpr w)]

theorem order (f : JoinedIn A a b) (g : JoinedIn B c d) (disj : Disjoint A B)
    (w : p < q) (a₀ : a.re ≤ p) (b₁ : q ≤ b.re) (c₀ : c.re ≤ p) (d₁ : q ≤ d.re)
    (l : ∀ x ∈ A, ∀ y ∈ B, x.re = p → y.re = p → y.im < x.im)
    (r : ∀ x ∈ A, ∀ y ∈ B, x.re = q → y.re = q → x.im < y.im) : False := by
  obtain ⟨x,m,y,n,e,h,s⟩ := truncate f a₀ w b₁
  obtain ⟨u,i,v,j,t,z,o⟩ := truncate g c₀ w d₁
  have le := left_end w e
  have lh := left_end w t
  have re := right_end w h
  have rh := right_end w z
  refine Log.Boundary.alternate (s.map (bend_cont p q)) (o.map (bend_cont p q))
    ?_ (top _ _ _) (top _ _ _) le.1 lh.1 re.1 rh.1 ?_ ?_ ?_
  · apply Set.disjoint_left.mpr
    rintro _ ⟨u,a,rfl⟩ ⟨v,b,eq⟩
    exact Set.disjoint_left.mp disj a.1 ((bend_inj w eq) ▸ b.1)
  · rw [le.2,lh.2]
    exact mul_lt_mul_of_neg_left (Real.exp_lt_exp.mpr (l _ m _ i e t)) (sub_neg.mpr w)
  · rw [lh.2,re.2]
    exact (mul_neg_of_neg_of_pos (sub_neg.mpr w) (Real.exp_pos _)).trans
      (mul_pos (sub_pos.mpr w) (Real.exp_pos _))
  · rw [re.2,rh.2]
    exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (r _ n _ j h z)) (sub_pos.mpr w)

end
end Voronoi.LinearSlice
