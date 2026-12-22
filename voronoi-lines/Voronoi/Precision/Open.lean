import Voronoi.Precision.Affine
import Voronoi.Arbitrary.Subfamily

/-!
# Angular separation survives restriction and perturbation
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

def DistinctDirections (L : ι → Site R3) (q : ℕ) :=
  ∀ i j, i ≠ j →
    ((L i).u = (L j).u ∨ (L i).u = -(L j).u) ∨
    1 ≤ ceiling q*Bundle.gap (L i).u (L j).u

theorem of_affine {L₀ : Finset (AffineSubspace ℝ R3)} {A₀ : ↥L₀ → Site R3}
    (h : ∀ i : L₀, Set.range (A₀ i).atStation = (i.val : Set R3))
    (p : (L₀ : Set (AffineSubspace ℝ R3)).Pairwise (fun i j =>
      ∀ u ∈ i.direction, ∀ v ∈ j.direction, ‖u‖ = 1 → ‖v‖ = 1 →
        u ≠ v → 1 ≤ ceiling q*‖u-v‖)) : DistinctDirections A₀ q := by
  intro i j ne
  by_cases same : (A₀ i).u = (A₀ j).u ∨ (A₀ i).u = -(A₀ j).u
  · exact .inl same
  right
  push Not at same
  have z := p i.property j.property (fun e => ne (Subtype.ext e)) _ (in_direction h i)
  have a := z _ (in_direction h j) (A₀ i).unit (A₀ j).unit same.1
  have b := z _ (j.val.direction.neg_mem (in_direction h j)) (A₀ i).unit
    (by rw [norm_neg,(A₀ j).unit]) same.2
  rw [Bundle.gap,dist_eq_norm,dist_eq_norm]
  exact (min_choice _ _).elim (fun e => by rw [e]; exact a) (fun e => by rw [e]; exact b)

end
end Voronoi.Precision
