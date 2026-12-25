import Voronoi.SlicePlans.Profiles

/-!
# A mark gives an observation before the next local plane
-/

namespace Voronoi.SlicePlans

open Finset Set Filter Exponent Exponent.Nearest Exponent.LiftedSlice Exponent.Count Exposure Exposure.Flow LinearSlice Log.Wall OffsetWalks
open scoped Classical
noncomputable section

variable {d q b n m k h J : ℕ} {S : Sample R3 (some d)}
variable {W : Finset S.label} {i j : S.label} {N X Y : R3} {A : Site R3}
variable {s : S.label → Bool} {F : S.label → S.label → Prop} {r r' : Fin (S.k+2)}
variable {α : Type} {δ : α → S.label}
variable {E T : Finset (α × α)} {e g z : α × α}
variable {L H : α × α → Fin b → ℝ} {B : Fin b → α × α → ℝ}
variable {D : α × α → Fin b → Finset S.label} {t : Fin b}
variable {f : View}

/-- Several vertices may represent one line. The neighbors of a
fixed vertex on one side represent distinct lines. -/
structure Roles {χ : Option ℕ} (S : Sample R3 χ) (δ : α → S.label) (E : Finset (α × α))
    (r r' : Fin (S.k+2)) : Prop where
  diff : r ≠ r'
  color : ∀ ⦃e⦄, e ∈ E → S.color (δ e.1) = r ∧ S.color (δ e.2) = r'
  simple : ∀ a, ∀ e ∈ E, ∀ g ∈ E, OffsetOrder.ends a e = OffsetOrder.ends a g →
    e ≠ g → δ (OffsetOrder.ends (!a) e) ≠ δ (OffsetOrder.ends (!a) g)

structure Slabs (S : Sample R3 (some d)) (δ : α → S.label) (E : Finset (α × α))
    (N : R3) (D : α × α → Fin b → Finset S.label) (s : S.label → Bool)
    (L H : α × α → Fin b → ℝ) (B : Fin b → α × α → ℝ)
    (r r' : Fin (S.k+2)) (k : ℕ) : Prop where
  roles : Roles S δ E r r'
  swap : ∀ e ∈ E, D e.swap = D e
  up : Active S N
  avoid : ∀ t z, ParallelPlanes.Apart S N (B t z)
  inc : ∀ z, StrictMono (fun i => B i z)
  times : MiddleLayers.Times E univ B (AffineStars.zone k)
  ord : ∀ z ∈ E, ∀ ⦃i j⦄, i < j → H z i < L z j
  pass : ∀ z ∈ E, ∀ e ∈ near E z (AffineStars.zone k), ∀ i,
    Both S N s (L z) (H z) (fun j => B j z) (δ e.1) (δ e.2) i (D e i)

def Separates (S : Sample R3 (some d)) (B : Fin b → α × α → ℝ) (f : View) :=
  ∀ t z, Function.Injective (fun i => (f.loc (S.L i) (B t z)).re)

end
end Voronoi.SlicePlans
