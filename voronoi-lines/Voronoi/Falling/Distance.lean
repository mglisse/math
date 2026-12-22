import Voronoi.Falling.Groups
import Voronoi.FixedWidth.Magnitude

/-!
# Following a path with ordinary distances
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

namespace Groups
variable (b : Groups S c ε η J δ a t h g)
include b

theorem turn (mk : k ∈ S.M) (mx : x ∈ i) (mj : j ∈ S.M) (my : y ∈ j)
    (path : Reach (Plateaus.Step S δ S.d g) k n i) (small : 2*(n*δ) ≤ η)
    (near : ‖S.Q j y-S.Q i x‖ ≤ η*S.d k) (gap : J*S.r i ≤ S.r j) :
    S.d k/1000 ≤ S.r i*‖normal S i x-normal S j y‖ := by
  have link : Reach (Link S 2 δ S.d) k n i := by
    clear small near gap mx
    induction path with
    | start => exact .start _
    | step _ e ih => exact .step ih e.toLink
  obtain ⟨z,hz,C,l,m,_⟩ := b.ordinary.steps.follow mk link mx
  have d := S.positive_d _ mk
  have s := b.setup
  have c₀ : 2000 ≤ J := by
    linarith only [s.band,mul_le_mul_of_nonneg_right s.sq s.jp.le,
      mul_le_mul_of_nonneg_right s.tiny s.jp.le]
  have e : ε ≥ n*δ + η := by linarith only [small,s.mesh,s.ph]
  have short : ‖S.Q j y-S.Q k z‖ ≤ ε*S.d k := by
    have r : ‖S.Q i x-S.Q k z‖ ≤ n*δ*S.d k := (l.span _ m).near
    linarith only [norm_sub_le_norm_sub_add_norm_sub (S.Q j y) (S.Q i x) (S.Q k z),
      r,near,mul_le_mul_of_nonneg_right e d.le]
  have a : ∀ u ∈ k, ‖Height.h (S.L z).u (S.Q k u-S.Q k z)‖ ≤ 1*S.d k := by
    intro u hu
    rw [one_mul]
    exact (Height.h_bound (S.L z).unit _).trans (Aspect.span mk hz hu)
  have f : 2000*S.r i ≤ S.r j :=
    (mul_le_mul_of_nonneg_right c₀ (S.positive_r _ (l.ok _ m).1).le).trans gap
  have v := FixedWidth.magnitude (p₂:=(j,y)) l s one_pos (by linarith only [e,s.ph])
    a m ⟨mj,my⟩ (span_one (mem_insert_self ..) short) f
  change S.d k ≤ 200*1*S.r i*‖normal S i x-normal S j y‖ at v
  linarith only [v,d]

end Groups

end
end Voronoi.Falling
