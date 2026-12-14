import Voronoi.Exponent.WideRule

/-!
# Reduction to the case of one small side
-/

namespace Voronoi.Exponent

open Nearest Local

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
variable {q D m : ℕ}

namespace NearFoot

def SideTest (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (q : ℕ) :=
  ∃ η ζ θ₀ : ℝ, 0 < η ∧ 0 < ζ ∧ ζ ≤ 1/2 ∧ 0 < θ₀ ∧
    ∀ θ : ℝ, 0 < θ → θ ≤ θ₀ → ∃ n l K, Disparate E q n l η θ ζ K

theorem height (seed : Frame E) (components : LiftedSlice.Uniform E q D)
    (p : Polar.Test E q) (cuts : AnnularCuts E q m) (test : SideTest E q) :
    UniformHeight E q := by
  obtain ⟨η,ζ,θ₀,pe,pz,sz,pt,g⟩ := test
  obtain ⟨α₀,θ₁,pa,pu,f⟩ := comparable seed cuts pe
  let α := min α₀ (min (1/100) (p.δ/2))
  let θ := min θ₀ (min θ₁ 1)
  have pd := p.pos
  have pos : 0 < α := by unfold α; positivity
  have ph : 0 < θ := by unfold θ; positivity
  have cap : α ≤ 1/100 := (min_le_right _ _).trans (min_le_left _ _)
  have cost : 2*α ≤ p.δ := by
    linarith only [show α ≤ p.δ/2 from (min_le_right _ _).trans (min_le_right _ _)]
  have b : θ ≤ θ₁ := (min_le_right _ _).trans (min_le_left _ _)
  have tiny : θ ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨n,l,K,low⟩ := f (show α ≤ α₀ from min_le_left _ _) b sz
  obtain ⟨r,t,J,high⟩ := g θ ph (min_le_left _ _)
  exact uniform seed pos cap ph tiny (solve seed components p pe pz cost
    (low.grow (le_max_left K J)) (high.grow (le_max_right K J)))

end NearFoot

theorem Nearest.tests_of_side (seed : Frame E)
    (components : ∀ q : ℕ, 0 < q → ∃ N, LiftedSlice.Uniform E q N)
    (angular : ∀ q : ℕ, 0 < q → Nonempty (Angular.Decomposition E q))
    (mixed : ∀ q : ℕ, 0 < q → ∃ m D, Mixed.Cuts E q m D)
    (high : ∀ q : ℕ, 0 < q → ∃ m D, Tall.Cuts E q m D)
    (localCuts : ∀ q : ℕ, 0 < q → ∃ D, AnnularCuts E q D)
    (side : ∀ q : ℕ, 0 < q → NearFoot.SideTest E q) : Tests E := by
  refine tests_of_heights seed components angular mixed high localCuts ?_
  intro q pos
  obtain ⟨D,c⟩ := components q pos
  obtain ⟨a⟩ := angular q pos
  obtain ⟨k,s⟩ := localCuts q pos
  obtain ⟨p⟩ := Polar.test seed a
  exact NearFoot.height seed c p s (side q pos)

end Voronoi.Exponent
