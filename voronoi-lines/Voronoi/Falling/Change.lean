import Voronoi.Falling.Signs

/-!
# Moving the comparison back to the pinned normals
-/

namespace Voronoi.Falling

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z z' x' y' : S.label}
variable {N O Z X Y U V Q W : R3} {b d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {a t h w p g : Finset S.label → ℝ}
variable {f : ℕ → ℕ} {root : Finset S.label → Finset S.label}
open Breadth Paths
variable {tag : Keys S n} {axis : Fin n → R3}

/-- Both radii are large enough in units of the given normal change. -/
def Ready (S : Sample R3 χ) (D : ℝ) (i : Finset S.label) (x : S.label)
    (j : Finset S.label) (y : S.label) :=
  D ≤ S.r i*‖normal S i x-normal S j y‖ ∧
  D ≤ S.r j*‖normal S i x-normal S j y‖

private theorem close (a : i ∈ S.M) (h : 1000*‖S.Q i u-S.Q i x‖ ≤ D)
    (p : D ≤ S.r i*‖X‖) : 1000*‖normal S i x-normal S i u‖ ≤ ‖X‖ := by
  apply le_of_mul_le_mul_left _ (S.positive_r _ a)
  linarith only [h,p,same_station a x u]

private theorem diff (h : 1000*‖X-U‖ ≤ ‖X-Y‖) (l : 1000*‖Y-V‖ ≤ ‖X-Y‖) :
    500*‖(X-Y)-(U-V)‖ ≤ ‖X-Y‖ := by
  rw [show (X-Y)-(U-V) = (X-U)-(Y-V) by abel]
  linarith only [h,l,norm_sub_le (X-U) (Y-V)]

private theorem charge (pr : 0 < r) (ph : 0 < H) (cost : 2*D^2 ≤ H*T)
    (p : T ≤ r*‖X‖) (d : 500*‖X-Y‖ ≤ ‖X‖) :
    D^2 ≤ r*(H*‖Y‖) := by
  have t : ‖X‖ ≤ 2*‖Y‖ := by linarith only [d,norm_le_norm_sub_add X Y,norm_nonneg X]
  linarith only [cost,mul_le_mul_of_nonneg_left p ph.le,
    mul_le_mul_of_nonneg_left t (mul_pos pr ph).le]

private theorem transfer (pos : 0 < T) (v : ‖V‖ = 1)
    (p : T ≤ r*‖X-Y‖) (d : 500*‖(X-Y)-Z‖ ≤ ‖X-Y‖)
    (read : ‖Z‖ ≤ 5*inner ℝ V Z) : Scales.Fall T r X Y V := by
  refine ⟨by linarith only [pos,p],?_⟩
  have h := abs_real_inner_le_norm V ((X-Y)-Z)
  rw [v,one_mul,inner_sub_right] at h
  rw [← inner_sub_right]
  linarith only [read,d,(abs_le.mp h).1,norm_le_norm_sub_add (X-Y) Z,norm_nonneg (X-Y)]

/-- The measured contacts u,v may differ from the pinned contacts x,y.
Only movements at most a small fraction of T are needed for this change. -/
theorem change {F : Frame R3} (b : Base S F)
    (m : i ∈ S.M) (l : j ∈ S.M) (a : u ∈ i) (e : v ∈ j)
    (pos : 0 < H) (lo : H ≤ S.d i)
    (width : ∀ a ∈ i, ∀ b ∈ i, ‖(S.L a).residual (S.Q i b)‖ ≤ 2*H)
    (test : FixedWidth.Probe S i u H V)
    (tiny : ‖normal S i u-normal S j v‖ ≤ 1/1000)
    (short : 1000000*S.d i ≤ D)
    (near : 1000000*‖S.Q j v-S.Q i u‖ ≤ D)
    (across : ∃ z ∈ i, 1000000*‖Height.h (S.L z).u (S.Q j v-S.Q i u)‖ ≤ H)
    (pt : 0 < T) (cost : 2*D^2 ≤ H*T)
    (first : 1000*‖S.Q i u-S.Q i x‖ ≤ T) (last : 1000*‖S.Q j v-S.Q j y‖ ≤ T)
    (gap : Ready S T i x j y) :
    Scales.Fall T (S.r i) (normal S i x) (normal S j y) (orient F.e (FixedWidth.look S i u V)) := by
  have d := diff (close m first gap.1) (close l last gap.2)
  have p := S.positive_r _ m
  have h : FixedWidth.Match S i j u v H D :=
    ⟨⟨m,l,a,e,pos,lo,width,short,near,charge p pos cost gap.1 d,
      charge (S.positive_r _ l) pos cost gap.2 d⟩,across⟩
  exact transfer pt (unit F.norme _) gap.1 d (b.turn h test tiny)

end
end Voronoi.Falling
