import Voronoi.Ribbon.Small

/-!
# Two moving contacts or a small contact on every step
-/

namespace Voronoi.Ribbon

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse Bundle
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v : S.label}
variable {N O Z T X Y U V : R3} {a b d m r s c θ τ ε δ σ h A B C D E H K M R ρ κ : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {z : Finset S.label → R3} {g : Finset S.label → Finset S.label}
variable {f : ℕ → ℕ} {w : Finset S.label → ℝ}

theorem diameter_test (V : Motion χ) (P : Angles χ) (z : Setup P c ε M) :
    ∃ (K : ℝ) (n : ℕ) (f : ℕ → ℕ), Slow f ∧ 1 ≤ K ∧ 1000000 ≤ ε*K ∧
    ∀ q (S : Sample R3 χ) h θ, SiteData P S c ε M h θ → Positioned S →
      (∀ i ∈ S.M, 4000*S.d i < S.r i) →
      ∀ A : Series S S.d n K, Ahead A ε M → Sparse univ A.record q (f (levels S.n)) := by
  obtain ⟨m,g,l,u⟩ := small_test V P c ε M
  let K := max 20100 (20100 / tol ε)
  have pos : 20100 ≤ K := le_max_left _ _
  have gap : 20100 ≤ tol ε*K := by
    rw [mul_comm,← div_le_iff₀ z.pos]
    exact le_max_right _ _
  refine ⟨K,m,g,l,by linarith only [pos],?_,?_⟩
  · unfold tol at gap
    linarith only [gap]
  intro q S h θ data p w A a
  refine (u q S _ θ K pos gap data A a).mono ?_
  intro x y g v
  obtain ⟨i,m,e⟩ := g v
  exact ⟨i,m,distant p e.mem (by norm_num : (201:ℝ) ≤ 4000) (w _ e.mem),e⟩

end
end Voronoi.Ribbon
