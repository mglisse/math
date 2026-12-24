import Voronoi.Axial.Track

/-!
# Uniform angular constants independent of the direction spread
-/

namespace Voronoi.Axial

open Exponent
open scoped Classical
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {f : Frame E} {i j k l a b c d : Site E}
variable {u v w p q z X Y Z V : E}
variable {U m n x y s t r R D H J K L M A B C α β γ ε η θ τ σ δ ρ : ℝ}

open Set

structure Scale (C K M ε δ α : ℝ) : Prop extends Angular.Tune C K M ε δ α where
  outer : 100*α ≤ 1/100000000
  inner : ε ≤ tol

theorem scales (wide : 100 ≤ C) :
    ∃ K M δ α ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → Scale C K M ε δ α := by
  obtain ⟨K,M,δ,α,ε₀,p,h⟩ := Angular.tune C (by linarith only [wide])
  refine ⟨K,M,δ,α,min ε₀ tol,lt_min p tol_pos,?_⟩
  intro ε pos he
  have t := h ε pos (he.trans (min_le_left _ _))
  refine ⟨t,?_,he.trans (min_le_right _ _)⟩
  have x : 400 ≤ K := by linarith only [wide,t.blocking]
  have z : 40000 ≤ M := by
    linarith only [t.margin,mul_le_mul wide x (by norm_num) t.pc.le]
  have pa := (t.box zero_lt_one).ap
  have ma := mul_le_mul z z (by norm_num) t.pm.le
  linarith only [t.travel,mul_le_mul_of_nonneg_left ma pa.le]

theorem Scale.box (T : Scale C K M ε δ α) (F : Arrow f i j θ η ε)
    (pos : 0 < θ) (size : 4*θ ≤ 1) (ph : 0 < η) (cap : η ≤ ε)
    (ht : t ∈ Icc (θ/2) (2*θ)) (pH : 0 < H)
    (pi : ‖i.p‖ ≤ δ*(H/M)*t) (pj : ‖j.p‖ ≤ δ*(H/M)*t) :
    Box f i j (H/M) (M*H) η δ α t := by
  let k := T.toTune
  have large : t ∈ Icc (θ/4) (4*θ) :=
    ⟨by linarith only [ht.1,pos],by linarith only [ht.2,pos]⟩
  have pt : 0 < t := by linarith only [ht.1,pos]
  have near := cap.trans k.looser
  have tilt : ε*θ ≤ δ*t := by
    linarith only [mul_le_mul_of_nonneg_right k.loose pt.le,mul_le_mul_of_nonneg_left ht.1 k.pos.le]
  refine ⟨⟨k.box pH,pt,large.2.trans size,⟨F.ni.trans near,F.ti.trans tilt⟩,
    ⟨F.nj.trans near,F.tj.trans tilt⟩,pi,pj,F.su _ large,F.sp _ large,?_⟩,
    ph,near,F.ni,F.nj,T.outer⟩
  rw [← view_eq]
  exact (F.widen pos T.inner).order_at pos (cap.trans T.inner) size large

end
end Voronoi.Axial
