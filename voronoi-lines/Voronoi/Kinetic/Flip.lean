import Voronoi.Kinetic.Circles
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Each selected equality is a transverse empty cocircularity
-/

namespace Voronoi.Kinetic

open Polynomial Set Filter
open scoped Classical Topology
noncomputable section

variable {α β τ : Type} {m n r : ℕ} {a b c d t u v w x y z R ε : ℝ}
variable {P Q : Polynomial ℝ} {M : α → Polynomial ℝ} {i k l h : α} {j : Fin m}

abbrev Label (m : ℕ) (α : Type) := Fin (m+1) ⊕ α
variable {U : α → ℝ → Plane} {d₀ : ℝ}

def tracks (m : ℕ) (M : α → Polynomial ℝ) (ε : ℝ) : Label m α → ℝ → Plane :=
  Sum.elim (fun j _ => blue ε j.val) (fun i => red (M i) ε)

theorem gap_level (p : 0 < Xr P ε t) (q : 0 < Xr Q ε t) (j : ℝ) :
    dist (red Q ε t) (center P j ε t)^2 - dist (blue ε j) (center P j ε t)^2 =
      ε*(level Q j ε t-level P j ε t)*Xr Q ε t := by
  rw [center,red_gap,size,level_eq j p]
  have e := (div_eq_iff q.ne').mp (level_eq j q)
  rw [e]
  ring

theorem gap_cross (p : 0 < Xr P ε t) (q : 0 < Xr Q ε t) (j : ℝ) :
    dist (red Q ε t) (center P j ε t)^2 - dist (blue ε j) (center P j ε t)^2 =
      ε * (cross Q P j ε t / Xr P ε t) := by
  rw [gap_level p q,level_sub _ _ _ _ _ q p]
  field_simp

theorem gap_simple (p : 0 < Xr P ε t) (q : 0 < Xr Q ε t) (e : 0 < ε) (j : ℝ)
    (a : cross Q P j ε t = 0) (h : speed Q P j ε t ≠ 0) :
    ∃ v ≠ 0, HasDerivAt (fun s =>
      dist (red Q ε s) (center P j ε s)^2 - dist (blue ε j) (center P j ε s)^2) v t := by
  have C (L) : Differentiable ℝ (Xr L ε) := by unfold Xr dx; fun_prop
  have D := (derivative_cross Q P j ε t).div ((C P t).hasDerivAt) p.ne'
  refine ⟨_,?_,(D.const_mul ε).congr_of_eventuallyEq ?_⟩
  · rw [a,zero_mul,sub_zero]
    exact mul_ne_zero e.ne' (div_ne_zero (mul_ne_zero h p.ne') (pow_ne_zero 2 p.ne'))
  have n (L) (s : 0 < Xr L ε t) := continuousAt_const.eventually_lt
    (C L t).continuousAt s
  filter_upwards [n P p,n Q q] with s u w
  exact gap_cross u w j

theorem diff_blue (p : 0 < Xr P ε t) (u : ℝ) : blue ε u ≠ red P ε t :=
  fun eq => p.ne (congrArg (fun x : Plane => x 0) eq)

theorem Event.distinct (g : Event M j ε t i k) (p : 0 < ε) :
    red (M i) ε t ≠ red (M k) ε t := by
  intro e
  have A := g.good.right i
  have B := g.good.right k
  have H := gap_cross A B (j.succ.val : ℝ)
  rw [← e,through _ A,sub_self] at H
  have q := (div_eq_zero_iff.mp
    ((mul_eq_zero.mp H.symm).resolve_left p.ne')).resolve_right A.ne'
  have r := (g.good.row (j:=j.castSucc) (j':=j.succ) p g.diff g.diff.symm g.zero q).1
  exact j.val.lt_succ_self.ne (congrArg (@Fin.val (m+1)) r)

theorem Event.flip (g : Event M j ε t i k) (p : 0 < ε) :
    Flip (tracks m M ε) t := by
  have A := g.good.right i
  have B := g.good.right k
  have z : cross (M k) (M i) j.val ε t = 0 := by rw [cross_self,g.zero,neg_zero]
  obtain ⟨v,d,e⟩ := gap_simple A B p j.val z
    (g.good.simple j.castSucc k i g.diff.symm z)
  refine ⟨_,.inl j.castSucc,.inl j.succ,.inr i,.inr k,center (M i) j.val ε,v,rfl,
    ?_,diff_blue A _,diff_blue B _,diff_blue A _,diff_blue B _,g.distinct p,center_ct _ A,
    ?_,?_,?_,d,e⟩
  · intro eq
    have H := congrArg (fun x : Plane => x 1) eq
    change ε*(j.val:ℝ) = ε*(j.succ.val:ℝ) at H
    simp only [Fin.val_succ,Nat.cast_add,Nat.cast_one] at H
    linarith
  · have c : Continuous (Xr (M i) ε) := by unfold Xr dx; fun_prop
    filter_upwards [continuousAt_const.eventually_lt c.continuousAt A] with u hu
    refine ⟨?_,through _ hu⟩
    simp only [tracks,Sum.elim_inl,Fin.val_castSucc,Fin.val_succ,Nat.cast_add,Nat.cast_one,center]
    exact blue_tie _ _ _
  · rw [← sub_eq_zero]
    change dist (red (M k) ε t) _ ^ 2 - dist (blue ε j.val) _ ^ 2 = 0
    rw [gap_cross A B,z,zero_div,mul_zero]
  rintro (l|l) a b c d
  · exact blue_high (fun e => a (congrArg Sum.inl e)) (fun e => b (congrArg Sum.inl e)) p _
  have f := g.exact (l:=l) p (fun e => c (congrArg Sum.inr e)) (fun e => d (congrArg Sum.inr e))
  rw [← sub_pos]
  change 0 < dist (red (M l) ε t) _ ^ 2 - dist (blue ε j.val) _ ^ 2
  rw [gap_level A (g.good.right l)]
  exact mul_pos (mul_pos p (sub_pos.mpr f)) (g.good.right _)

end
end Voronoi.Kinetic
