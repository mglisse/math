import Voronoi.Paths.Force

/-!
# Changing the last normal and rounding the obstacle direction
-/

namespace Voronoi.Paths

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v : S.label}
variable {N O Z X Y U V Q W : R3} {b d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {w : Finset S.label → ℝ}
variable {f : ℕ → ℕ}
variable {N₀ : ℕ}
variable {z z' : S.label}
open Breadth
variable {t a : Finset S.label → ℝ}
variable {m l₀' : ℕ}
variable {tag : Keys S n} {axis : Fin n → R3}
variable {C₀ : Finset (Finset S.label × S.label)} {p₀ p₁ p₂ : Finset S.label × S.label}

theorem replace (p : Setup c ε η J) (pr : 0 < r)
    (u : ‖U‖ = 1) (v : ‖U-V‖ ≤ c)
    (l : T ≤ 32000*r*‖X-Y‖) (h : ‖X-Y‖ ≤ 8*inner ℝ U (X-Y))
    (near : r*‖Y-Z‖ ≤ ε*T) :
    Scales.Fall (T/2) r X Z V := by
  have sm : 3200000*ε ≤ 1 := by linarith only [p.small,p.cube,p.sq,p.tiny]
  have small : 100*‖Y-Z‖ ≤ ‖X-Y‖ := by
    apply le_of_mul_le_mul_left _ pr
    linarith only [near,mul_le_mul_of_nonneg_left l p.pe.le,
      mul_le_mul_of_nonneg_right sm (mul_nonneg pr.le (norm_nonneg (X-Y)))]
  have up : ‖X-Z‖ ≤ ‖X-Y‖+‖Y-Z‖ := norm_sub_le_norm_sub_add_norm_sub ..
  have low : ‖X-Y‖ ≤ ‖X-Z‖+‖Y-Z‖ := by
    rw [norm_sub_rev Y Z]
    exact norm_sub_le_norm_sub_add_norm_sub ..
  constructor
  · linarith only [l,mul_le_mul_of_nonneg_left small pr.le,
      mul_le_mul_of_nonneg_left low pr.le,mul_nonneg pr.le (norm_nonneg (Y-Z))]
  have z := (real_inner_le_norm (U-V) (X-Z)).trans
    (mul_le_mul_of_nonneg_right v (norm_nonneg _))
  have b := real_inner_le_norm U (Z-Y)
  rw [u,one_mul,norm_sub_rev Z] at b
  rw [inner_sub_left,inner_sub_right,inner_sub_right] at z
  rw [inner_sub_right] at h b
  linarith only [h,small,up,z,b,mul_le_mul_of_nonneg_right p.tiny (norm_nonneg (X-Z)),
    norm_nonneg (Y-Z)]

/-- On the line used to connect two observations, it is enough to
have a direction close to some direction of the path. -/
theorem Span.change {C' : Finset (Contact S)} (e : Span S C₀ b d X Y) (pb : 0 < b)
    (close : ∀ p ∈ C₀, ∃ q ∈ C', ‖dir S p-dir S q‖ ≤ 8*b) :
    Span S C' b (9*d) X Y := by
  have nd := (norm_nonneg _).trans e.near
  refine ⟨by linarith only [e.near,nd],?_⟩
  intro Z M m f
  have g : Controls S C₀ Z (M+8*b*‖Z‖) := by
    intro p h
    obtain ⟨q,l,c⟩ := close _ h
    have a := (abs_real_inner_le_norm (dir S p-dir S q) Z).trans
      (mul_le_mul_of_nonneg_right c (norm_nonneg _))
    rw [inner_sub_left] at a
    exact abs_le.mpr ⟨by linarith only [(abs_le.mp a).1,(abs_le.mp (f _ l)).1],
      by linarith only [(abs_le.mp a).2,(abs_le.mp (f _ l)).2]⟩
  linarith only [e.test _ _ (by positivity) g,mul_nonneg nd m]

def bridge (S : Sample R3 χ) (b d : ℝ) (i : Finset S.label) (x : S.label)
    (j : Finset S.label) (y u : S.label) :=
  Span S {(i,x),(i,u),(j,y)} b d (S.Q i x) (S.Q j y)

/-- The last vector Z need not be the normal used to test the obstacle.
For the inner order it will be the normal at a different contact. -/
def Answer (S : Sample R3 χ) (c ε J b T D : ℝ) (i : Finset S.label) (x : S.label)
    (V : R3) :=
  ∀ j ∈ S.M, ∀ y ∈ j, ∀ u ∈ i,
    bridge S b (ε/100*D) i x j y u →
    Scales.Trigger J c T (S.r i) (S.r j) ‖normal S i x-normal S j y‖ →
    ∀ Z, S.r i*‖normal S j y-Z‖ ≤ ε*(2*T) →
    Scales.Fall T (S.r i) (normal S i x) Z V

end
end Voronoi.Paths
