import Voronoi.Bearings.Panel

/-!
# The pair estimate under the condition on returns along a line
-/

namespace Voronoi.Bearings

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {S : Sample R3} {i j k l : Finset S.label} {x y : S.label}
variable {N O Z X Y U V Q W : R3} {b d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {w : Finset S.label → ℝ}
variable {f : ℕ → ℕ}
variable {N₀ : ℕ}
variable {z z' : S.label}
open Breadth
variable {t a : Finset S.label → ℝ}
variable {m l₀' : ℕ}

open Travel Paths
variable {H₀ ℓ α β γ : ℝ} {w₀ w₁ : Finset S.label → ℝ}
variable {Q₀ : Finset S.label → R3}
variable {F₀ : Finset (Finset S.label)}

variable {p : Axial.Parameters} {C₀ : Axial.Mesh p}
variable {g : Finset S.label → Finset S.label}
variable {N₁ : Finset S.label → R3}
variable {G : S.label → S.label → Prop}
variable {sign : Finset S.label → S.label → Bool}
variable {R₀ : R3}

open Azimuth
variable {C₁ : Departure.Gauge} {A₁ : Departure.Net C₁}
variable {Z₁ : S.label → R3} {μ ν : ℝ} {a₁ b₁ : Fin n → ℝ}

theorem parameters (C₁ : Departure.Gauge) :
    ∃ p : Axial.Parameters, p.ε ≤ C₁.ε/4 ∧ C₁.K ≤ p.K := by
  obtain ⟨p⟩ := Axial.parameters
  let ε := min p.ε (C₁.ε/4)
  have he : 0 < ε := lt_min p.pos (by have := C₁.pos; positivity)
  let K := max (max p.K C₁.K) (8/ε)
  have g : p.K ≤ K := (le_max_left ..).trans (le_max_left ..)
  have t : 8 ≤ ε*K := by
    rw [mul_comm]
    exact (div_le_iff₀ he).mp (le_max_right ..)
  refine ⟨⟨p.fmt,p.δ,p.set,ε,he,?_,p.D,p.length,p.wide,K,p.gap.trans g,t⟩,
    min_le_right ..,(le_max_right ..).trans (le_max_left ..)⟩
  exact (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)).trans p.small

def test (A₁ : Departure.Net C₁) (tiny : p.ε ≤ C₁.ε/2) (large : C₁.K ≤ p.K) : Test p where
  property S B := Aligned S B (p.ε/16)
  sub s h := h.sub s
  face := Aligned.face
  steps := 3*A₁.steps
  fee h := Orders.density (fee A₁ h)
  slow := (fee_slow A₁).density
  run c := Checks.single (fun unit I _ => panel A₁ tiny large unit c I)

theorem bound :
    ∃ ν : ℝ, 0 < ν ∧ ∀ K : ℝ, 1 ≤ K →
      Guard.Bound (χ:=none) (Rule (fun S B => Aligned S B ν) K) := by
  obtain ⟨C⟩ := Departure.gauge
  obtain ⟨A⟩ := Departure.net C
  obtain ⟨p,t,g⟩ := parameters C
  exact ⟨p.ε/16,by have := p.pos; positivity,fun _ pk => (test (p:=p) A (by linarith only [t,C.pos]) g).bound pk⟩

end
end Voronoi.Bearings
