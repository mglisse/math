import Voronoi.Beacons.Data

/-!
# Comparing the pressures at the two indices
-/

namespace Voronoi.Beacons

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {a t : Finset S.label → ℝ}
open Breadth Paths
open Precision
variable {b₀' : Finset S.label → ℕ} {r₀ s₀ : ℕ} {T₀ U₀ : Finset S.label}
open ShortPairs
variable {b : Finset S.label → ℕ}
open Stations Midpoints
variable {f : Frame R3} {o : Bool} {P₀ : R3} {a₁ b₁ δ₁ : ℝ}
variable {o' : Bool}
open Rails Barriers

/-- A single bit in each cell replaces a partition by radius.
It compares the cell radius with a geometric mean of the diameter
and a lower bound for the pressure. -/
def low (C d ρ : ℝ) : Bool := decide (C*d ≤ ρ)

theorem pressure (p : Seen S a t i x y A O ρ) (q : Seen S a t j x v A O ρ)
    (band : C^2*a i ≤ 1) (cp : 0 ≤ C)
    (same : low C (S.d j) ρ = low C (S.d i) ρ) :
    C * length S j x v ≤ 10^25*t i := by
  by_cases h : C*S.d i ≤ ρ
  · have l : C*S.d j ≤ ρ := of_decide_eq_true (same.trans (decide_eq_true h))
    exact (mul_le_mul_of_nonneg_left (Aspect.span q.hit.mem q.hit.left q.hit.right)
      cp).trans (l.trans p.atCell.large)
  have e : C*ρ ≤ t i := by
    have d := mul_le_mul_of_nonneg_left (le_of_not_ge h) cp
    rw [p.eq] at d
    linarith only [d,mul_le_mul_of_nonneg_left band p.pt.le]
  linarith only [e,mul_le_mul_of_nonneg_left q.span cp,p.pt]

def Return (S : Sample R3 χ) (t : Finset S.label → ℝ)
    (i j k : Finset S.label) (x y v u : S.label) :=
  (u = y ∧ Near S t i k x y u) ∨ (u = v ∧ Near S t j k x v u)

end
end Voronoi.Beacons
