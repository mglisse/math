import Voronoi.Exponent.LowTest

/-!
# The threshold between close and separated contacts

Fix c, K and the required sample count. First choose the close
tolerance, then choose the chord threshold and all separated
constants. There is one positive tolerance for the original data.
-/

namespace Voronoi.Exponent.Tall

open Local

variable {K c ξ : ℝ} {n : ℕ}

def Precision (K c ξ : ℝ) (n : ℕ) : Prop :=
  ∃ (J μ σ γ : ℝ) (a : ℕ → ℝ), 2 ≤ J ∧ 1/J ≤ c ∧ CloseUniform J 1 μ σ n a ∧
    3*ξ+γ ≤ μ ∧ ξ ≤ σ ∧ 4*ξ ≤ γ ∧
  ∃ (L η δ : ℝ) (b : ℕ → ℝ), Bounds K γ L ∧ 1/L ≤ c ∧ Uniform L η δ n b ∧
    3*ξ ≤ η ∧ ξ ≤ δ

theorem precision (K : ℝ) (pc : 0 < c) (n : ℕ) :
    ∃ r : ℝ, 0 < r ∧ ∀ ξ ≤ r, Precision K c ξ n := by
  let J := max 2 (1/c)
  have bj : 2 ≤ J := le_max_left _ _
  have pj : 0 < J := by linarith only [bj]
  have low : 1/J ≤ c := by
    rw [div_le_iff₀ pj,mul_comm]
    exact (div_le_iff₀ pc).mp (le_max_right _ _)
  obtain ⟨a,μ,σ,pm,ps,_,_,d⟩ :=
    close_uniform n (show 1 ≤ J by linarith only [bj]) zero_lt_one
  let γ := min c (μ/2)
  have pg : 0 < γ := by unfold γ; positivity
  obtain ⟨L,h⟩ := bounds K pg
  obtain ⟨b,η,δ,pe,pd,_,_,g⟩ := uniform n (show 1 ≤ L by linarith only [h.big])
  let r := min (min σ (γ/4)) (min (η/3) δ)
  refine ⟨r,by unfold r; positivity,fun ξ small => ?_⟩
  have v := small.trans (min_le_left _ _)
  have w := small.trans (min_le_right _ _)
  have q : ξ ≤ γ/4 := v.trans (min_le_right _ _)
  have t : ξ ≤ η/3 := w.trans (min_le_left _ _)
  exact ⟨J,μ,σ,γ,a,bj,low,d,by linarith only [q,pm,show γ ≤ μ/2 from min_le_right _ _],
    v.trans (min_le_left _ _),by linarith only [q],L,η,δ,b,h,h.sep.trans (min_le_left _ _),
    g,by linarith only [t],w.trans (min_le_right _ _)⟩

end Voronoi.Exponent.Tall
