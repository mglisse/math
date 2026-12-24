import Voronoi.Lending.Contact
import Voronoi.Stations.Report

/-!
# Recording one cell color per winning line
-/

namespace Voronoi.Lending

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z z' x' y' : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {a t h w p g : Finset S.label → ℝ}
variable {f : ℕ → ℕ} {root : Finset S.label → Finset S.label}
open Breadth Paths Stations
variable {tag : Keys S n} {axis : Fin n → R3}
variable {b : Frame R3} {B₁ B₂ : Site R3} {D₀ : R3} {α β γ : ℝ}
variable {F₀ : Finset (Finset S.label)} {r₀ : Finset S.label → Finset S.label}


theorem tags {β : Type} (S : Sample R3 χ) (c : Finset S.label → R3 × R3 → β) :
    ∃ z : Finset S.label → Fin (S.k+2) → β, ∀ i ∈ S.M, ∀ x ∈ i,
      z i (S.color x) = c i (datum S i x) := by
  haveI : Nonempty S.label := Fintype.card_pos_iff.mp S.positive
  choose! r u e using fun i m b => S.s.complete (S:=i) m b
  refine ⟨fun i b => c i (datum S i (r i b)),?_⟩
  intro i m x h
  have a : r i (S.color x) = x := S.s.inj i m (u _ m _) h (e _ m _)
  exact congrArg (fun y => c i (datum S i y)) a

theorem apart (b : Falling.Ordinary S c ε η J δ a t g) (m : i ∈ S.M)
    (r : k ∈ S.M) (e : Guard.band S i = Guard.band S j)
    (l : J*t k ≤ dist (datum S i x) (datum S j x)) :
    J*S.d k ≤ ‖S.Q i x-S.Q j x‖ ∨
    J*(t k/2) ≤ S.r i*‖normal S i x-normal S j x‖ := by
  rw [datum_dist e] at l
  rcases le_max_iff.mp l with u|u
  · exact .inl ((mul_le_mul_of_nonneg_left (b.le r) b.setup.jp.le).trans u)
  right
  have z := u.trans (mul_le_mul_of_nonneg_right (radius_ends m).1 (norm_nonneg _))
  linarith only [z,mul_pos b.setup.jp (b.pt _ r)]

end
end Voronoi.Lending
