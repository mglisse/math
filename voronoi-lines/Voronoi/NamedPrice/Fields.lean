import Voronoi.NamedPrice.Labels

/-!
# Partitioning once before the spatial argument
-/

namespace Voronoi.NamedPrice

open Finset Exponent Exponent.Count Exponent.Nearest Tier RadialKeys
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {A B C D G H K M R c ε η δ ξ z : ℝ} {D₀ : DiameterRows.Scheme d}
variable {P : Sample R3 (some d) → Prop} {γ : Type} {name : S.label → S.label → γ}

theorem fields (k : 0 < K) (sub : Hereditary P)
    (test : Guard.Bound (χ:=some d) (fun S => P S ∧ Labeled S K) (Rate .height 1)) :
    Guard.Bound P (Rate .height 1) := by
  obtain ⟨J,g⟩ := pow_unbounded_of_one_lt K (by norm_num : (1:ℝ) < 2)
  refine BandCost.layers test (Rate.const (((J+2)^2)^4)) ?_
  intro S h
  obtain ⟨δ,c,m,a⟩ := Copies.marked g.le (Chords.slope S) (Chords.volume S)
  refine ⟨δ,c,m,?_⟩
  intro i l
  have b : (S.piece c i).M ⊆ S.M := fun _ h => (mem_fiber.mp h).1
  exact ⟨sub S h _ b,label k (a i l)⟩

/-- All functions and constants are allowed to depend on L, the
number of copies of a partner on one star. -/
def Trapped (P : Sample R3 (some d) → Prop) (K G : ℝ) :=
  ∀ L, ∃ x y, Rate .height 0 x ∧ Rate .height 1 y ∧
    ∀ h, 0 < x h ∧ ∀ {S : Sample R3 (some d)}, P S →
      ∀ {γ : Type} {name : S.label → S.label → γ}, StarInputs.Keys S name K →
        NamedRows.Bound S name S.d G h L (x h) (y h)

end
end Voronoi.NamedPrice
