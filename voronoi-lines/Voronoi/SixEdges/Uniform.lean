import Voronoi.SixEdges.Slice
import Voronoi.Log.FixedFar

/-!
# Uniform constants for the block order
-/

namespace Voronoi.SixEdges

open Finset Exponent Exponent.Count Exponent.Nearest
open scoped Classical
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {χ : Option ℕ} {S : Sample E χ} {q n m D : ℕ} {G : TestGraph S q}

open Local
variable {S : Sample E} {G : TestGraph S q} {K ξ r κ : ℝ}
variable {s : Scale E} {O T P U Q R : E} {f g h : Frame E} {δ γ σ η ε u b d μ : ℝ}
variable {A : Annuli n κ} {a : ℕ → ℝ}

open Log

structure Test (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (q D : ℕ) (K ε : ℝ) : Prop where
  pos : 0 < ε
  small : ε ≤ 1
  block : ∀ {S : Sample E} {G : TestGraph S q} {s : Scale E} {O : E} {g : Frame E} {κ : ℝ} {n : ℕ} {A : Annuli n κ},
    Annular s G O g.T ε A → Fine A ε → ∀ {Q P R U : E},
    Base s O G.A Q P g.N K ε →
    Base s O G.B R U g.N K ε →
    1/K ≤ ‖Q-R‖ → Q-R = ‖Q-R‖ • g.N →
    defects q D < n → Blocks G

theorem uniform (cuts : AnnularCuts E q D) (big : 1 ≤ K) :
    ∃ ε, Test E q D K ε := by
  obtain ⟨a,μ,σ,r,ξ,δ,η,e,d,b⟩ := budget_exists 1 big
  have pr := b.list.pr (zero_lt_one.trans_le big)
  have pd := b.list.pd
  have pm := b.pm
  let ε := min μ (min δ r)
  have p : 0 < ε := by unfold ε; positivity
  have x : ε ≤ μ := min_le_left _ _
  have u : ε ≤ δ := (min_le_right _ _).trans (min_le_left _ _)
  have y : ε ≤ r := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨ε,p,y.trans b.limit,?_⟩
  intro S G s O g κ n A w fine Q P R U l t size normal many
  obtain ⟨f,ra⟩ := (l.grow x).reference b
  obtain ⟨h,rb⟩ := (t.grow x).reference b
  exact blocks (w.grow u) (fine.grow p (u.trans b.target) b.list.tiny y)
    ra rb b cuts ((size_far G D).trans_lt many) normal size

end
end Voronoi.SixEdges
