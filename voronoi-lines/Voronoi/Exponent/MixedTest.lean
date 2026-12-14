import Voronoi.Exponent.MixedGraph

/-!
# The mixed projection on actual diameter blocks

The lower endpoint of the foot gap, the block separations and the
length of the series are chosen once per test. None of the geometric
constants depend on the input size.
-/

namespace Voronoi.Exponent.Mixed

open Nearest Finset Count

variable {χ : Option ℕ}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {S : Sample E χ} {N : E} {q m n D : ℕ} {C c η K : ℝ}

def radial (a : Axis S N C) (w : Away S N c) (pc : 0 < c) (pk : 0 < K)
    (B : Series S S.d n (K*C/c)) : Series S (S.rad N) n K where
  part := B.part
  sub := B.sub
  full := B.full
  gaps x y gap i hi j hj := by
    have e := B.gaps gap _ hi _ hj
    rw [div_mul_eq_mul_div,div_lt_iff₀ pc] at e
    change K*‖S.W N i‖ < ‖S.W N j‖
    linarith only [mul_le_mul_of_nonneg_left (a.horizontal (B.sub _ hi)) pk.le,
      e,w _ (B.sub _ hj)]

theorem test [ProperSpace E] (seed : Frame E) (cuts : Cuts E q m D) :
    UniformMixed E q := by
  intro C c η big pc low pos high
  obtain ⟨r⟩ := Ratios.exists_of big pc low pos high
  obtain ⟨J,μ,σ,a,u,p,prec⟩ := precision r.lower_pos
    (by linarith only [r.upper_bd] : 1 ≤ r.upper) (count q D)
  obtain ⟨ξ,px,ux,fine⟩ := r.fine p
  obtain ⟨R,sep⟩ := separation r px
  obtain ⟨b,code,close⟩ := Exponent.mesh E 1 (half_pos px)
  let γ := Fin b × Fin b × Fin b
  let size := Fintype.card γ*(m+1+1)+1
  refine ⟨r.δ,r.pd,r.sd,2*R*C/c,size,Series.price γ size,?_⟩
  intro S N A w _ B
  let Y := radial A w pc (by linarith only [sep.two] : 0 < 2*R) B
  refine Sparse.grow ?_ (Nat.le_mul_of_pos_right _ (Budget.levels_pos S.n))
  refine Y.coded (tag S N code) (F:=fun x y => Tiny S r.δ x ∧ Huge S η y)
    (Nat.lt_succ_self _) ?_
  intro W G e h
  have d : Context G N r ξ := ⟨A,w,fine,fun f => (e f).1,fun f => (e f).2⟩
  exact .inr (d.exclude seed cuts (prec ξ px.le ux) sep close h)

end Voronoi.Exponent.Mixed
