import Voronoi.Crown.Tiny

/-!
# One set of gap constants for all motion tests
-/

namespace Voronoi.Crown

open Finset Exponent Exponent.Count Nearest Budget Endpoint Timeline ContactOrder Tier
open scoped Classical
noncomputable section

variable {μ : Tier.Basis}
variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j : Finset S.label} {x y : S.label}
variable {b n k q L C h m D : ℕ} {R K ε s t d r δ η J : ℝ}
variable {H F : Finset (Edge S)} {e w z : Edge S} {a : Bool} {P : ListData S b K} {k' : Fin b}
variable {d₀ : ℕ} {f g x₀ y₀ : ℕ → ℕ} {V : ℕ → Short.Motion χ} {Z : Short.Angles χ}

def Tests (μ : Basis) (χ : Option ℕ) :=
  ∀ L : ℕ, ∃ (b : ℕ → ℕ) (K : ℝ) (f : ℕ → ℕ),
    (∀ i, 0 < b i) ∧ 1 ≤ K ∧ Rate μ 0 b ∧ Rate μ 2 f ∧
    ∀ {S : Sample R3 χ} {H : Finset (Edge S)} {P : ListData S (b (levels S.n)) K},
      P.Valid H L → Cheap H (f (levels S.n))

theorem split (g : LongTest χ) (a : Current.Profile μ V) (z : Rate μ 0 Z.labels) : Tests μ χ := by
  obtain ⟨n,d⟩ := Spatial.packing Data (3+1)
  intro L
  obtain ⟨m,C,R,pm,pr,h⟩ := g L
  obtain ⟨K,r,q,l,t⟩ := gaps Z R
  have b := length a Z
  refine ⟨_,K,_,fun i => Nat.add_pos_left pm _,pr.trans r,
    (Rate.const m).add (b.add b),
    (Rate.const C).add ((fee_bound a z b L).mul (.const (2*(n*2)))),?_⟩
  intro S H P v
  exact pointwise (V (levels S.n)) Z d h pr r q l t v

end
end Voronoi.Crown
