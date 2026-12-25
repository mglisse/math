import Voronoi.Log.Crosscut

/-!
# Disjoint paths in a closed strip preserve order at its two ends
-/

namespace Voronoi.StripPaths

open Finset Exponent Log.Boundary
open scoped Classical
noncomputable section

open Plane
open scoped unitInterval

variable {f g : I → ℂ} {a b c d : ℂ} {u v : ℝ}

theorem upper (h : Avoids f a) (p : ∀ t, a.im ≤ (f t).im) :
    transport f a = branch (f 1 - a) / branch (f 0 - a) := by
  have r (t : I) : 0 ≤ (f t-a).im := sub_nonneg.mpr (p t)
  refine h.ratio_of (fun t => branch (f t-a)) (branch_cont.comp (h.cont.sub continuous_const))
    (fun t => branch_ne (r t) (sub_ne_zero.mpr (h.miss t))) ?_
  intro t
  rw [branch_sq (r t),branch_sq (r 0)]

theorem lower (h : Avoids f a) (p : ∀ t, (f t).im ≤ a.im) :
    transport f a = branch (a - f 1) / branch (a - f 0) := by
  have r (t : I) : 0 ≤ (a-f t).im := sub_nonneg.mpr (p t)
  refine h.ratio_of (fun t => branch (a-f t)) (branch_cont.comp (continuous_const.sub h.cont))
    (fun t => branch_ne (r t) (sub_ne_zero.mpr (h.miss t).symm)) ?_
  intro t
  rw [branch_sq (r t),branch_sq (r 0),← neg_sub a (f t),← neg_sub a (f 0),neg_div_neg_eq]

theorem switch (h : a.im = b.im) (l : a.re < b.re) :
    branch (a-b) = branch (b-a)*Complex.I := by
  have z : (a-b).im = 0 := sub_eq_zero.mpr h
  have t : (a-b).re < (0 : ℂ).re := sub_neg.mpr l
  simpa using branch_switch z rfl t

private theorem algebra (na : a ≠ 0) (nb : b ≠ 0) (nc : c ≠ 0) (nd : d ≠ 0)
    (eq : a/(b*Complex.I) * (c/a) = d/b * (c*Complex.I/d)) : False := by
  have nz := Complex.I_ne_zero
  have u : a/(b*Complex.I) * (c/a) = c/(b*Complex.I) := by field_simp
  have v : d/b * (c*Complex.I/d) = c*Complex.I/b := by field_simp
  rw [u,v] at eq
  have bad := (div_eq_div_iff (mul_ne_zero nb nz) nb).mp eq
  rw [show c*Complex.I*(b*Complex.I) = c*b*Complex.I^2 by ring,Complex.I_sq] at bad
  exact (mul_ne_zero nc nb) (by linear_combination (norm := ring) bad / 2)

theorem ordered (m : Miss f g)
    (p : ∀ t, u ≤ (f t).im ∧ (f t).im ≤ v) (q : ∀ t, u ≤ (g t).im ∧ (g t).im ≤ v)
    (x : (f 0).im = u) (y : (g 0).im = u) (z : (f 1).im = v) (w : (g 1).im = v)
    (l : (f 0).re < (g 0).re) : (f 1).re < (g 1).re := by
  have h := z.trans w.symm
  rcases lt_or_gt_of_ne (show (f 1).re ≠ (g 1).re from
    fun e => m.apart 1 1 (Complex.ext e h)) with a|a
  · exact a
  have e := m.corners
  rw [upper (m.hor 0) (fun t => y ▸ (p t).1),
    lower (m.ver 1) (fun t => z ▸ (q t).2),
    upper (m.ver 0) (fun t => x ▸ (q t).1),
    lower (m.hor 1) (fun t => w ▸ (p t).2),
    switch (x.trans y.symm) l,switch h.symm a] at e
  have uv := (p 0).1.trans (p 0).2
  exact (algebra (branch_ne (by simp [z,y,uv]) (sub_ne_zero.mpr (m.apart 1 0)))
    (branch_ne (by simp [y,x]) (sub_ne_zero.mpr (m.apart 0 0).symm))
    (branch_ne (by simp [z,w]) (sub_ne_zero.mpr (m.apart 1 1)))
    (branch_ne (by simp [w,x,uv]) (sub_ne_zero.mpr (m.apart 0 1).symm)) e).elim

end
end Voronoi.StripPaths
