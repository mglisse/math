import Voronoi.Log.OrderData
import Voronoi.Exponent.PlaneRoots
import Voronoi.Exponent.Stereo

/-!
# Alternating endpoints in a half-plane by square root transport
-/

namespace Voronoi.Log

open Finset Exponent Exponent.Count
open scoped Classical

variable {α β γ ι κ : Type} {s t r d n m k b h q : ℕ}

namespace Boundary

open scoped unitInterval
open Plane

variable {f g : I → ℂ} {a b c d : ℂ}

noncomputable def branch (a : ℂ) : ℂ :=
  ⟨Real.sqrt ((‖a‖+a.re)/2),Real.sqrt ((‖a‖-a.re)/2)⟩

theorem branch_cont : Continuous branch := by
  exact Complex.equivRealProdCLM.symm.continuous.comp
    (show Continuous fun a : ℂ =>
      (Real.sqrt ((‖a‖+a.re)/2),Real.sqrt ((‖a‖-a.re)/2)) by fun_prop)

theorem branch_sq (h : 0 ≤ a.im) : branch a ^ 2 = a := by
  let u := Real.sqrt ((‖a‖+a.re)/2)
  let v := Real.sqrt ((‖a‖-a.re)/2)
  have both := abs_le.mp (Complex.abs_re_le_norm a)
  have h₁ : u^2 = (‖a‖+a.re)/2 := Real.sq_sqrt (by linarith)
  have h₂ : v^2 = (‖a‖-a.re)/2 := Real.sq_sqrt (by linarith)
  have norm := Complex.sq_norm a
  rw [Complex.normSq_apply] at norm
  have eq : (2*u*v)^2 = a.im^2 := by
    rw [mul_pow,mul_pow,h₁,h₂]
    linarith
  have pos : 0 ≤ 2*u*v := mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
    (Real.sqrt_nonneg _)
  rw [sq]
  apply Complex.ext
  · change u*u-v*v = _
    linarith
  · change u*v+v*u = _
    linarith [sq_eq_sq₀ pos h |>.mp eq]

theorem branch_ne (h : 0 ≤ a.im) (nz : a ≠ 0) : branch a ≠ 0 := by
  intro eq
  have t := branch_sq h
  rw [eq,zero_pow (by decide : 2 ≠ 0)] at t
  exact nz t.symm

theorem branch_switch (ha : a.im = 0) (hb : b.im = 0) (lt : a.re < b.re) :
    branch (a-b) = branch (b-a)*Complex.I := by
  have pos : 0 < (b-a).re := by simp [lt]
  have zero : (b-a).im = 0 := by simp [ha,hb]
  have n : ‖b-a‖ = (b-a).re := by
    have e := Complex.sq_norm (b-a)
    rw [Complex.normSq_apply,zero,mul_zero,add_zero,← sq] at e
    exact (sq_eq_sq₀ (norm_nonneg _) pos.le).mp e
  have n' : ‖a-b‖ = ‖b-a‖ := norm_sub_rev _ _
  have split : (a-b).re = -(b-a).re := by simp
  have x : ‖a-b‖+(a-b).re = 0 := by linarith
  have y : ‖a-b‖-(a-b).re = ‖b-a‖+(b-a).re := by linarith
  have q : ‖b-a‖-(b-a).re = 0 := by linarith
  apply Complex.ext <;> simp only [branch,Complex.mul_re,Complex.mul_im,Complex.I_re,
    Complex.I_im,x,y,q,zero_div,Real.sqrt_zero,mul_zero,mul_one,sub_zero,add_zero]

theorem transport_eq (af : Avoids f a) (hf : ∀ t, 0 ≤ (f t).im) (ha : a.im = 0) :
    transport f a = branch (f 1 - a) / branch (f 0 - a) := by
  have h (t) : 0 ≤ (f t - a).im := by simpa [ha] using hf t
  refine af.ratio_of (fun t => branch (f t-a)) (branch_cont.comp (af.cont.sub continuous_const))
    (fun t => branch_ne (h t) (sub_ne_zero.mpr (af.miss t))) ?_
  intro t
  rw [branch_sq (h t),branch_sq (h 0)]

private theorem algebra (na : a ≠ 0) (nb : b ≠ 0) (nc : c ≠ 0) (nd : d ≠ 0)
    (eq : b/(a*Complex.I) * (c/(b*Complex.I)) = d/a * (c*Complex.I/(d*Complex.I))) :
    False := by
  have nz := Complex.I_ne_zero
  have u : b/(a*Complex.I) * (c/(b*Complex.I)) = c/(a*Complex.I^2) := by
    field_simp
  have v : d/a * (c*Complex.I/(d*Complex.I)) = c/a := by field_simp
  rw [u,v,Complex.I_sq,mul_neg_one,div_neg] at eq
  exact (div_ne_zero nc na) (by linear_combination (norm := ring) -eq / 2)

theorem no_cross (a : Miss f g) (hf : ∀ t, 0 ≤ (f t).im) (hg : ∀ t, 0 ≤ (g t).im)
    (f₀ : (f 0).im = 0) (f₁ : (f 1).im = 0) (g₀ : (g 0).im = 0) (g₁ : (g 1).im = 0)
    (ab : (f 0).re < (g 0).re) (bc : (g 0).re < (f 1).re)
    (cd : (f 1).re < (g 1).re) : False := by
  have eq := a.corners
  have ad := ab.trans (bc.trans cd)
  rw [transport_eq (a.hor 0) hf g₀,transport_eq (a.ver 1) hg f₁,
    transport_eq (a.ver 0) hg f₀,transport_eq (a.hor 1) hf g₁,
    branch_switch f₀ g₀ ab,branch_switch g₀ f₁ bc,branch_switch f₁ g₁ cd,
    branch_switch f₀ g₁ ad] at eq
  exact algebra (branch_ne (by simp [g₀,f₀]) (sub_ne_zero.mpr (a.apart 0 0).symm))
    (branch_ne (by simp [f₁,g₀]) (sub_ne_zero.mpr (a.apart 1 0)))
    (branch_ne (by simp [g₁,f₁]) (sub_ne_zero.mpr (a.apart 1 1).symm))
    (branch_ne (by simp [g₁,f₀]) (sub_ne_zero.mpr (a.apart 0 1).symm)) eq

end Boundary

end Voronoi.Log
