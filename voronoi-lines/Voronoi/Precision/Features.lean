import Voronoi.Precision.Generic
import Voronoi.Levels.Transfer
import Voronoi.Incidence.Affine

/-!
# Connected features, memberships and incidences at arbitrary ties and intersections
-/

namespace Voronoi.Precision

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {S : Sample R3} {i j k l : Finset S.label} {x y u v z z' x' y' : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ m : ℕ} {P : Angles} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {a t h w p g : Finset S.label → ℝ}
variable {f : ℕ → ℕ} {root : Finset S.label → Finset S.label}
open Breadth Paths
variable {tag : Keys S n} {axis : Fin n → R3}
variable {ι : Type} {L₁ : ι → Site R3} {M₀ : Finset (Finset ι)}
variable {r₀ : Finset ι → ℕ} {u₀ : ι × ι → ℕ}
open Arbitrary Filter
open scoped Topology
variable {B₀ : ι → Site R3} {j₀ : Type} {v₀ : j₀ ↪ ι}

theorem all_counts :
    ∃ (K k : ℕ), 0 < K ∧
    ∀ L : Finset (AffineSubspace ℝ R3), L.Nonempty →
    (∀ i ∈ L, Module.finrank ℝ i.direction = 1) →
    ∀ q : ℕ, (L : Set (AffineSubspace ℝ R3)).Pairwise (fun i j =>
      ∀ u ∈ i.direction, ∀ v ∈ j.direction, ‖u‖ = 1 → ‖v‖ = 1 →
        u ≠ v → 1 ≤ ceiling q*‖u-v‖) →
    (lineDiagram L).Finite ∧ (lineMemberships L).Finite ∧ (lineIncidences L).Finite ∧
      (lineDiagram L).ncard + (lineMemberships L).ncard + (lineIncidences L).ncard ≤
      K * (budget k q L.card * L.card^2) := by
  obtain ⟨k,v⟩ := nearby
  obtain ⟨d,pos,use⟩ := Germ.local_transfer
  refine ⟨d,k,pos,?_⟩
  intro L ne m q a
  choose F g using fun i : L => Lines.realization (m i.val i.property)
  obtain ⟨gen,records⟩ := v F q (Lines.distinct g) (of_affine g a)
  rw [Fintype.card_coe] at gen records
  exact use L ne F g _ (positive _ _ _) gen records

theorem convert_features (pn : 1 ≤ n)
    (u : m ≤ n₀ * (budget k₀ q n * n^2)) :
    (m:ℝ) ≤ Repetition.constant n₀ 0 k₀ * (q+4:ℝ) * (n:ℝ)^2 *
      (1+Real.log (1+Real.log (n:ℝ)))^k₀ := by
  have v := Repetition.convert_count (X:=n₀) (m:=(q+4)*n^2) (d:=0) (k:=k₀) (Y:=m) pn
    (u.trans_eq (by unfold budget; ring))
  push_cast at v
  exact v.trans_eq (by ring)

end
end Voronoi.Precision
