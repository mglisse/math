import Voronoi.MixedBlocks.Mixed
import Voronoi.Exponent.MixedDecomposition

/-!
# Uniform mixed test with a consecutive order
-/

namespace Voronoi.MixedBlocks

open Finset Exponent Exponent.Count Exponent.Nearest Set Local Height Mixed Log
open scoped Classical
noncomputable section

open Exposure Log.Arc Exposure.Parabolic
variable {d q n b m D k : ℕ} {S : Sample R3 (some d)} {G : TestGraph S q}
variable {Y : Layout S} {safe : Safety S}
variable {δ ξ K H M R : ℝ} {N X O P Q T : R3}
variable {v e e₁ e₂ : R3} {p t w C c η l u J μ σ : ℝ} {a : ℕ → ℝ} {r : Mixed.Ratios C c η}
variable {x y : S.label}

structure Test (d : ℕ) (C c η δ ξ B : ℝ) (n : ℕ) : Prop where
  pos : 0 < ξ
  tiny : ξ ≤ 1/4
  pin : 0 < δ
  small : δ ≤ η
  steps : 1 ≤ n
  rise : 1 ≤ B
  block : ∀ {S : Sample R3 (some d)} {N : R3} {G : TestGraph S 0},
    Axis S N C → Away S N c → (∀ e, Tiny S δ (G.x e)) → (∀ e, Huge S η (G.y e)) →
    ∀ {A : Series S (S.rad N) n B}, Views A G ξ → SixEdges.Blocks G

theorem uniform (d : ℕ) (big : 201 ≤ C) (pc : 0 < c) (low : c ≤ 1/100)
    (pos : 0 < η) (high : η ≤ 1/4) : ∃ δ ξ B n, Test d C c η δ ξ B n := by
  obtain ⟨m,D,cuts⟩ := RealAlgebra.Context.mixed 0
  obtain ⟨r⟩ := Ratios.exists_of big pc low pos high
  obtain ⟨J,μ,σ,a,u,p,prec⟩ := precision (half_pos r.lower_pos)
    (by linarith only [r.upper_bd] : 1 ≤ 2*r.upper) (Log.defects 0 D+1)
  obtain ⟨ξ,px,ux,fine⟩ := r.fine (half_pos p)
  obtain ⟨R,sep⟩ := separation r px
  refine ⟨r.δ,ξ,2*R,m+loss d (cap 0)+1+2,px,fine.tiny,r.pd,r.sd,by omega,
    by linarith only [sep.two],?_⟩
  intro S N G ax aw s l A v
  exact order Frame.euclidean cuts (prec _ (by positivity) (by linarith only [ux])) sep ⟨ax,aw,fine,s,l⟩ v

end
end Voronoi.MixedBlocks
