import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Tactic

/-!
# Square root transport along two disjoint plane paths

For a path f missing z take the square root of (f(t)-z)/(f(0)-z)
starting at 1. Its final value is transport f z. If f and g miss
each other, lifting the normalized difference on the square gives
the same product along either route to the opposite corner.
-/

namespace Voronoi.Exponent.Plane

open scoped unitInterval Classical
open Set

abbrev Punctured := {z : ℂ // z ≠ 0}

def one : Punctured := ⟨1,one_ne_zero⟩

noncomputable def square (z : Punctured) : Punctured := ⟨z.val^2,pow_ne_zero _ z.property⟩

theorem cover : IsCoveringMap square := isCoveringMap_npow 2 (by norm_num)

variable {f g : I → ℂ} {z : ℂ}

structure Avoids (f : I → ℂ) (z : ℂ) : Prop where
  cont : Continuous f
  miss : ∀ t, f t ≠ z

namespace Avoids

variable (a : Avoids f z)

noncomputable def ratio (a : Avoids f z) : C(I,Punctured) where
  toFun t := ⟨(f t-z)/(f 0-z),div_ne_zero (sub_ne_zero.mpr (a.miss _)) (sub_ne_zero.mpr (a.miss _))⟩
  continuous_toFun := ((a.cont.sub continuous_const).div_const _).subtype_mk _

theorem start : a.ratio 0 = square one :=
  Subtype.ext (show (f 0-z)/(f 0-z) = (1:ℂ)^2 by
    rw [div_self (sub_ne_zero.mpr (a.miss _)),one_pow])

noncomputable def root (a : Avoids f z) := cover.liftPath a.ratio one a.start

theorem sq (t : I) : (a.root t).val^2 = (f t-z)/(f 0-z) :=
  congrArg Subtype.val (congrFun (cover.liftPath_lifts a.ratio one a.start) t)

end Avoids

noncomputable def transport (f : I → ℂ) (z : ℂ) :=
  if a : Avoids f z then (a.root 1).val else 0

theorem Avoids.squared (a : Avoids f z) :
    (transport f z)^2 * (f 0-z) = f 1-z := by
  rw [transport,dif_pos a,a.sq,div_mul_cancel₀ _ (sub_ne_zero.mpr (a.miss _))]

theorem Avoids.nonzero (a : Avoids f z) : transport f z ≠ 0 := by
  rw [transport,dif_pos a]
  exact (a.root 1).property

theorem Avoids.ratio_of (a : Avoids f z) (v : I → ℂ) (hv : Continuous v)
    (pv : ∀ t, v t ≠ 0) (sq : ∀ t, v t^2 / v 0^2 = (f t-z)/(f 0-z)) :
    transport f z = v 1 / v 0 := by
  let w (t : I) : Punctured := ⟨v t / v 0,div_ne_zero (pv t) (pv 0)⟩
  have eq : w = a.root := by
    refine (cover.eq_liftPath_iff a.start).mpr ⟨(hv.div_const _).subtype_mk _,?_,?_⟩
    · funext t
      exact Subtype.ext ((div_pow _ _ 2).trans (sq t))
    · exact Subtype.ext (div_self (pv _))
  rw [transport,dif_pos a,← eq]

structure Miss (f g : I → ℂ) : Prop where
  left : Continuous f
  right : Continuous g
  apart : ∀ s t, f s ≠ g t

namespace Miss

variable (a : Miss f g)
include a

theorem hor (t : I) : Avoids f (g t) := ⟨a.left,fun s => a.apart s t⟩

theorem ver (t : I) : Avoids g (f t) := ⟨a.right,fun s => (a.apart t s).symm⟩

noncomputable def diff (a : Miss f g) : C(I × I,Punctured) where
  toFun p := ⟨(f p.1-g p.2)/(f 0-g 0),
    div_ne_zero (sub_ne_zero.mpr (a.apart _ _)) (sub_ne_zero.mpr (a.apart _ _))⟩
  continuous_toFun := (((a.left.comp continuous_fst).sub
    (a.right.comp continuous_snd)).div_const _).subtype_mk _

theorem lift_square : ∃ v : I × I → ℂ, Continuous v ∧ (∀ p, v p ≠ 0) ∧
    ∀ s t, v (s,t)^2 = (f s-g t)/(f 0-g 0) := by
  let w := (a.ver 0).root
  have zero (t : I) : a.diff (0,t) = square (w t) := by
    apply Subtype.ext
    change (f 0-g t)/(f 0-g 0) = (w t).val^2
    rw [show (w t).val^2 = _ from (a.ver 0).sq t,← neg_sub (g t) (f 0),
      ← neg_sub (g 0) (f 0),neg_div_neg_eq]
  let r := cover.liftHomotopy a.diff w zero
  exact ⟨fun p => (r p).val,continuous_subtype_val.comp r.continuous,
    fun p => (r p).property,fun s t => congrArg Subtype.val
      (congrFun (cover.liftHomotopy_lifts a.diff w zero) (s,t))⟩

theorem corners : transport f (g 0)*transport g (f 1) =
    transport g (f 0)*transport f (g 1) := by
  obtain ⟨v,c,p,e⟩ := a.lift_square
  have h (t : I) : transport f (g t) = v (1,t)/v (0,t) := by
    refine (a.hor t).ratio_of (fun s => v (s,t))
      (c.comp (continuous_id.prodMk continuous_const)) (fun s => p _) ?_
    intro s
    rw [e,e,div_div_div_cancel_right₀ (sub_ne_zero.mpr (a.apart _ _))]
  have w (s : I) : transport g (f s) = v (s,1)/v (s,0) := by
    refine (a.ver s).ratio_of (fun t => v (s,t))
      (c.comp (continuous_const.prodMk continuous_id)) (fun t => p _) ?_
    intro t
    rw [e,e,div_div_div_cancel_right₀ (sub_ne_zero.mpr (a.apart _ _)),
      ← neg_sub (g t) (f s),← neg_sub (g 0) (f s),neg_div_neg_eq]
  rw [h,w,w,h]
  field_simp [p]

end Miss
end Voronoi.Exponent.Plane
