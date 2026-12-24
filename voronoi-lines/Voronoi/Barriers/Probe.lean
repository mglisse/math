import Voronoi.Barriers.End

/-!
# Only the isolated third contact can supply the probe
-/

namespace Voronoi.Barriers

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {a t : Finset S.label → ℝ}
open Breadth Paths
open Precision
variable {b₀' : Finset S.label → ℕ} {r₀ s₀ : ℕ} {T₀ U₀ : Finset S.label}
open ShortPairs
variable {b : Finset S.label → ℕ}
open Stations Midpoints
variable {f : Frame R3} {o : Bool} {P₀ : R3} {a₁ b₁ δ₁ : ℝ}
variable {o' : Bool}

namespace End
variable (p : End S a i x y D B f o o')
include p

theorem short_side (h : u = x ∨ u = y) (l : 1000*|T| ≤ S.d i)
    (w : W = S.Q i u+T • (S.L u).u) :
    ‖(S.L x).residual W‖ ≤ 5*B*Powers.width S i x y := by
  rw [w,← Stations.projected S i,add_sub_right_comm,map_add,map_smul]
  have b := p.one
  have n : 0 ≤ Powers.width S i x y := (norm_nonneg _).trans (le_max_left ..)
  rcases h with rfl|rfl
  · have g : Height.h (S.L u).u (S.L u).u = 0 := by
      have h := Bundle.horizontal_direction (S.L u).unit (S.L u).u
      rw [sub_self,norm_zero] at h
      exact norm_eq_zero.mp (le_antisymm h (norm_nonneg _))
    rw [sub_self,map_zero,g,smul_zero,add_zero,norm_zero]
    exact mul_nonneg (by linarith only [b]) n
  apply (norm_add_le ..).trans
  rw [Stations.projected,norm_smul,Real.norm_eq_abs]
  have gap := p.gap
  rw [Flight.gap_small (S.L x).unit (S.L u).unit p.tilt,norm_sub_rev] at gap
  have g : ‖Height.h (S.L x).u (S.L u).u‖ ≤ ‖(S.L u).u-(S.L x).u‖ :=
    Bundle.horizontal_direction (S.L x).unit (S.L u).u
  have s : |T| ≤ D := by linarith only [l,abs_nonneg T,p.diam]
  have e : ‖(S.L x).residual (S.Q i u)‖ ≤ Powers.width S i x u := le_max_left ..
  linarith only [e,mul_le_mul s g (norm_nonneg _) p.pos.le,gap,mul_le_mul_of_nonneg_right b n]

theorem sight (q : Stretch.Visit S a t i x z) (labels : i = {x,y,z}) :
    Sight S a t i x z f o := by
  obtain ⟨W,g,rfl⟩ := p.sign
  obtain ⟨u,h,T,l,w⟩ := g.obs
  have j : u = z := by
    by_contra v
    rw [labels] at h
    simp only [mem_insert,mem_singleton,v,or_false] at h
    have d := p.short_side h l w
    have b := p.one
    have e : D ≤ B*(8000*(5*B*Powers.width S i x y)) :=
      p.wide.trans (mul_le_mul_of_nonneg_left (g.wide.trans
        (mul_le_mul_of_nonneg_left d (by norm_num))) (zero_le_one.trans b))
    linarith only [e,p.narrow,p.pos]
  subst u
  refine ⟨q,W,?_,?_,rfl⟩
  · rw [w]; exact on_shift ..
  rw [w,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,(S.L z).unit,mul_one]
  linarith only [l,q.long,abs_nonneg T]

end End

end
end Voronoi.Barriers
