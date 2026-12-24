import Voronoi.Barriers.Bin

/-!
# Local comparisons using only one short end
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

/-- Either record on a short end can give these bounds. -/
structure Near (S : Sample R3 χ) (t : Finset S.label → ℝ)
    (i j : Finset S.label) (x y v : S.label) : Prop where
  left : length S i x y ≤ 10^40*t j
  right : length S j x v ≤ 10^40*t i
  fromLeft : ‖S.Q j x-S.Q i x‖ ≤ 10^40*t i
  fromRight : ‖S.Q j x-S.Q i x‖ ≤ 10^40*t j

theorem Near.symm (p : Near S t i j x y v) : Near S t j i x v y := by
  refine ⟨p.right,p.left,?_,?_⟩ <;> rw [norm_sub_rev]
  · exact p.fromRight
  exact p.fromLeft

theorem near (p : Seen S a t i x y A O ρ) (q : Seen S a t j x v B O ρ) :
    Near S t i j x y v := by
  have l : ‖S.Q j x-S.Q i x‖ ≤ 100*ρ := by
    rw [← dist_eq_norm]
    linarith only [p.near,q.near,dist_triangle_left (S.Q j x) (S.Q i x) O]
  have u : 100*ρ ≤ 10^40*t i := by linarith only [p.atCell.large,p.pt]
  have w : 100*ρ ≤ 10^40*t j := by linarith only [q.atCell.large,q.pt]
  exact ⟨p.span.trans w,q.span.trans u,l.trans u,l.trans w⟩

theorem time (p : Thin S a t i x y B) (h : B ≤ A) :
    ScaleLe A 2 (t i) (length S i x y) :=
  (p.to_time.trans p.pos.le p.to_chord).grow p.pos.le h p.pl.le

theorem Near.size (d : Near S t i j x y v) (p : Thin S a t i x y B)
    (h : B ≤ A) : ScaleLe A 3 (length S j x v) (length S i x y) :=
  le_trans d.right ((time p h).top (le_trans (by norm_num) (p.big.trans h))
    (p.pos.le.trans h) p.pt.le)

theorem Near.move (d : Near S t i j x y v) (p : Thin S a t i x y B)
    (h : B ≤ A) : ScaleLe A 3 ‖S.Q j x-S.Q i x‖ (length S i x y) :=
  le_trans d.fromLeft ((time p h).top (le_trans (by norm_num) (p.big.trans h))
    (p.pos.le.trans h) p.pt.le)

end
end Voronoi.Beacons
