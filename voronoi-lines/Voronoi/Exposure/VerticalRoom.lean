import Voronoi.Exposure.VerticalLimits

/-!
# Uniform choices for the vertical comparison
-/

namespace Voronoi.Exposure

open Finset Exponent Exponent.Nearest Set Filter
open scoped Classical Topology
noncomputable section

open Count Log Log.Panel
variable {d q n b m D k : ℕ} {S : Sample R3 (some d)} {G : TestGraph S q}
variable {Y : Layout S} {safe : Safety S} {W V : Finset S.label} {i j : S.label}
variable {δ ξ K H M R : ℝ} {N X O P Q T : R3} {L U : Fin n → ℝ}
open Exponent.Height Exponent.Tall Metric
namespace High
variable {x y : S.label} {B : Series S (S.Z N) (n+2) (M*R)}

def Room (Y : Layout S) (N O Q T : R3) (K H ξ δ : ℝ) (L U : Fin n → ℝ) : Prop :=
  (∀ i j, Data N (S.L j) (z N (S.L i).p) H K → Data N (Y.1 j) (z N (Y.1 i).p) H (2*K)) ∧
  ∀ W i j V k, S.Hit W i j → S.Z N W ∈ Icc (L k) (U k) →
    dist (S.W N W) O < ξ/2 →
    dist (axis N (S.X W) (S.L i)) Q < ξ/2 → dist (axis N (S.X W) (S.L j)) T < ξ/2 →
    1/8 ≤ ‖rad N (S.X W) (S.L i)‖ → 1/8 ≤ ‖rad N (S.X W) (S.L j)‖ →
    Range N O Q T K ξ δ (L k) (U k) (Y.1 i) (Y.1 j) (Y.2 (W,i,j,V))

theorem prepare (a : Band S N K) (h : 0 < H) (p : 0 < δ) (L U : Fin n → ℝ) (O Q T : R3) (ξ : ℝ) :
    ∀ᶠ Y in 𝓝 (start S), Room Y N O Q T K H ξ δ L U := by
  simp only [Room,eventually_and,eventually_all]
  exact ⟨fun i j => data h (zero_lt_one.trans_le a.big) i j,
    fun _ _ _ V _ b v u l r e f => limits p a b v u l r e f V⟩

theorem moved (a : Band S N K) (h : 0 < H) (g : Good Y safe)
    (r : Room Y N O Q T K H ξ δ L U)
    (tail : ∀ e, ∃ i, S.Hit i (G.x e) (G.y e) ∧ H ≤ S.Z N i) :
    ∀ i j, Data N ((g.move G).sites j) (z N ((g.move G).sites i).p) H (2*K) := by
  intro i j
  have t := (G.last a h tail).data a.unit h i j
  rw [G.site_label,G.site_label] at t
  unfold TestGraph.sites
  rw [(g.move G).site_label,(g.move G).site_label]
  exact r.1 _ _ t

end High

end
end Voronoi.Exposure
