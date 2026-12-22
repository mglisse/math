import Voronoi.Scales.Rows

/-!
# Choosing a sufficient gap in effective diameters
-/

namespace Voronoi.Scales

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v : S.label}
variable {N O Z T X Y U V Q W : R3} {b d r s c θ τ ε δ σ h A B C D E H K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {w : Finset S.label → ℝ}
variable {f : ℕ → ℕ}
variable {N₀ : ℕ}
variable {z z' : S.label}
open Breadth
variable {a : ℝ → ℝ} {t : Finset S.label → ℝ} {A₀ : Finset R3} {g : Frame K A₀}
variable {m l₀' : ℕ}
variable {tag : Keys S n} {axis : Fin n → R3}

structure Spacing (K ε η M : ℝ) : Prop where
  big : 20100 ≤ M
  jump : 40200 ≤ (ε/100000)*M
  scale : ∀ {a : ℝ → ℝ}, Law K a → ∀ ⦃B C⦄, 0 < B → 0 < C →
    M*diam a B < diam a C → Jump η B C

theorem spacing (K : ℝ) (pe : 0 < ε) (ph : 0 < η) : ∃ M, Spacing K ε η M := by
  let R := 2048/meshSize η
  have pm : 0 < meshSize η := by unfold meshSize; positivity
  obtain ⟨L,h,z⟩ := factor K R
  let M := max 20100 (max (40200/(ε/100000)) (R*L))
  refine ⟨M,le_max_left ..,(div_le_iff₀' (by positivity : 0 < ε/100000)).mp
    (le_max_of_le_right (le_max_left ..)),?_⟩
  intro a law B C pb pc u
  by_contra! deny
  unfold Jump at deny
  have w : C ≤ R*B := by
    unfold R
    rw [div_mul_eq_mul_div,le_div_iff₀' pm]
    exact not_lt.mp deny
  have c := mul_le_mul w (z law pb pc w) (law.pos pc).le (pc.le.trans w)
  have l : R*L ≤ M := le_max_of_le_right (le_max_right ..)
  apply u.not_ge
  unfold diam
  linarith only [c,mul_le_mul_of_nonneg_right l (mul_pos pb (law.pos pb)).le]

namespace Plan
variable (p : Plan S K c ε η J a t w tag axis)
include p

theorem scale (g : Spacing K ε η M) (mi : i ∈ S.M) (mj : j ∈ S.M) (d : M*w i < w j) :
    Jump η (t i) (t j) := by
  rw [p.size _ mi,p.size _ mj] at d
  exact g.scale p.law (p.pt _ mi) (p.pt _ mj) d

theorem units (mi : i ∈ S.M) (mj : j ∈ S.M) (h : w i ≤ 2*w j) :
    a (t i) ≤ 2*a (t j) := by
  rcases le_total (t i) (t j) with l|l
  · linarith only [p.law.mono (p.pt _ mi) l,p.pa mj]
  rw [p.size _ mi,p.size _ mj,diam,diam] at h
  apply le_of_mul_le_mul_left _ (p.pt _ mj)
  linarith only [h,mul_le_mul_of_nonneg_right l (p.pa mi).le]

end Plan

end
end Voronoi.Scales
