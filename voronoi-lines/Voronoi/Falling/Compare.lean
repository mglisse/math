import Voronoi.Falling.Borrow

/-!
# Comparing at the shared line or at the pinned contacts
-/

namespace Voronoi.Falling

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z z' x' y' : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {a t h w p g : Finset S.label → ℝ}
variable {f : ℕ → ℕ} {root : Finset S.label → Finset S.label}
open Breadth Paths
variable {tag : Keys S n} {axis : Fin n → R3}

/-- The later diameter is small, or the later width is very small. -/
def EitherEnd (S : Sample R3 χ) (h w : Finset S.label → ℝ) (i j : Finset S.label) :=
  100000000*S.d j ≤ w i ∨ h j < h i

namespace Plan
variable (b : Plan S c ε η J h w p tag axis)
include b

theorem pos (m : i ∈ S.M) : 0 < w i := b.toBorrow.pos m

theorem reach (mi : i ∈ S.M) (d : ‖Z‖ ≤ 2*(ε/100000)*w i) :
    100000000*‖Z‖ ≤ w i := by
  have r : 1000000*ε ≤ 1 := by linarith only [b.setup.small,b.setup.cube,b.setup.sq,b.setup.cap]
  linarith only [d,mul_le_mul_of_nonneg_right r (b.pos mi).le,b.pos mi]

theorem same (mi : i ∈ S.M) (a : x ∈ i) (mj : j ∈ S.M) (d : y ∈ j)
    (hu : u ∈ i) (hv : u ∈ j)
    (near : ‖S.Q j y-S.Q i x‖ ≤ 2*(ε/100000)*w i)
    (eq : h i = h j) (color : tag i x = tag j y) (r : Ready S (p i) i x j y) :
    Scales.Fall (p i) (S.r i) (normal S i x) (normal S j y) (axis (tag i x)) := by
  refine b.vote _ mi _ a _ mj _ d _ a _ d _ hu ?_ ?_ ?_ r
  · linarith only [b.reach mi near,b.pos mi]
  · have e : 1000000*ε ≤ 1 := by linarith only [b.setup.small,b.setup.cube,b.setup.sq,b.setup.cap]
    linarith only [b.close _ mi _ a _ mj _ d _ hu hv eq color,
      mul_le_mul_of_nonneg_right e (b.posH _ mi).le,b.posH _ mi]
  rw [sub_self,norm_zero,mul_zero]
  exact (b.pt _ mi).le

theorem shared (mi : i ∈ S.M) (a : x ∈ i) (mj : j ∈ S.M) (d : y ∈ j)
    (hu : u ∈ i) (hv : u ∈ j)
    (near : ‖S.Q j y-S.Q i x‖ ≤ 2*(ε/100000)*w i)
    (choice : EitherEnd S h w i j) (r : Ready S (p i) i x j y) :
    Scales.Fall (p i) (S.r i) (normal S i x) (normal S j y) (axis (tag i u)) := by
  have e := b.reach mi near
  have p := b.pos mi
  have m : 10000000*‖S.Q j y-S.Q i u‖ ≤ w i := by
    linarith only [norm_sub_le_norm_sub_add_norm_sub (S.Q j y) (S.Q i x) (S.Q i u),
      e,Aspect.span mi hu a,b.toBorrow.small mi,p]
  rcases choice with l|l
  · refine b.vote _ mi _ hu _ mj _ hv _ a _ d _ hu ?_ ?_ ?_ r
    · linarith only [norm_sub_le_norm_sub_add_norm_sub (S.Q j u) (S.Q j y) (S.Q i u),
        m,Aspect.span mj d hv,l,p]
    · change 1000000*‖Height.h (S.L u).u ((S.L u).foot (S.X j)-(S.L u).foot (S.X i))‖ ≤ _
      rw [map_sub,Bundle.offset,Bundle.offset,sub_self,norm_zero,mul_zero]
      exact (b.posH _ mi).le
    linarith only [l,b.strong _ mi,p,Aspect.span mj d hv]
  refine b.vote _ mi _ hu _ mj _ d _ a _ d _ hu ?_ ?_ ?_ r
  · linarith only [m,p]
  · change 1000000*‖Height.h (S.L u).u (S.Q j y-(S.L u).foot (S.X i))‖ ≤ _
    rw [Bundle.residual]
    linarith only [b.width _ mj _ hv _ d,b.gap _ mi _ mj l]
  rw [sub_self,norm_zero,mul_zero]
  exact (b.pt _ mi).le

theorem ready (mi : i ∈ S.M) (a : x ∈ i) (mj : j ∈ S.M) (d : y ∈ j)
    (near : ‖S.Q j y-S.Q i x‖ ≤ 2*(ε/100000)*w i)
    (test : Scales.Trigger J c (p i) (S.r i) (S.r j) ‖normal S i x-normal S j y‖) :
    Ready S (p i) i x j y := by
  rcases test with k|⟨k,l⟩
  · have t := b.force _ mi _ a _ mj _ d (by linarith only [b.reach mi near,b.pos mi]) k
    have r : S.r i ≤ S.r j := by
      linarith only [k,mul_le_mul_of_nonneg_right b.setup.high (S.positive_r _ mi).le,S.positive_r _ mi]
    exact ⟨t,t.trans (mul_le_mul_of_nonneg_right r (norm_nonneg _))⟩
  have cost (r : ℝ) (v : 0 < r)
      (z : p i ≤ c*r*‖normal S i x-normal S j y‖) :
      p i ≤ r*‖normal S i x-normal S j y‖ := by
    linarith only [z,mul_le_mul_of_nonneg_right b.setup.cap
      (mul_nonneg v.le (norm_nonneg (normal S i x-normal S j y)))]
  exact ⟨cost _ (S.positive_r _ mi) k,cost _ (S.positive_r _ mj) l⟩

end Plan

end
end Voronoi.Falling
