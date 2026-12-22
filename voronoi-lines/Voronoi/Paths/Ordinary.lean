import Voronoi.Paths.Gap

/-!
# Following a group using only the gap in contact diameters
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
variable {signs : Bool → Bool} {V₀ W₀ : R3} {B₀ : ℕ}

theorem span_one {C₀ : Finset (Contact S)} {p₀ : Contact S} (e : p₀ ∈ C₀)
    (d₀ : ‖Y-X‖ ≤ d) : Span S C₀ 1 d X Y := by
  refine Span.project e d₀ ?_
  rw [one_mul]
  exact (Height.h_bound (S.L p₀.2).unit _).trans d₀

theorem ordinary (pd : 0 < δ)
    (tiny : ∀ i ∈ S.M, ∀ j ∈ S.M, 2*S.d i ≤ S.d j → 1000000*S.d i ≤ δ*S.d j) : PathData S 2 δ (fun _ => 1) S.d := by
  refine ⟨⟨pd,fun _ _ => one_pos,fun _ _ => (mul_one _).symm,fun _ _ _ _ _ => le_rfl,
    fun _ _ l m => tiny _ l _ m⟩,?_⟩
  intro i k mi mk _ gap x y C e hx hy
  exact span_one e (by linarith only [Aspect.span mi hx hy,tiny _ mi _ mk gap, S.positive_d _ mi])

end
end Voronoi.Paths
