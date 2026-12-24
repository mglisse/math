import Voronoi.TwoScales.Entries

/-!
# The test at the lower end of a path
-/

namespace Voronoi.TwoScales

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {a t : Finset S.label → ℝ}
open Breadth Paths Copies SpatialTree
variable {β : Type} [Fintype β] {π₀ : β → S.label} {name : S.label → S.label → β}
variable {W₀ : Chords.Table S n} {L₀ : Finset S.label → S.label → S.label → ℝ} {e : Bool}

open ShortPairs

structure Wide (S : Sample R3 χ) (a : Finset S.label → ℝ) (K : ℝ)
    (i : Finset S.label) (x y : S.label) : Prop where
  short : 1000000000*K*ShortPairs.length S i x y ≤ S.d i
  left : a i*S.d i ≤ K*‖side S i x y‖
  right : a i*S.d i ≤ K*‖side S i y x‖

theorem Wide.symm (h : Wide S a K i x y) : Wide S a K i y x :=
  ⟨by rw [length_comm]; exact h.short,h.right,h.left⟩

theorem Wide.pin (h : Wide S a K i x y) (p : ShortPairs.Setup S a t K) (l : S.Hit i x y)
    (s : Small S O (ShortPairs.length S i x y) i (head e x y)) :
    Pin S a K O i (head e x y) (head (!e) x y) := by
  unfold Small at s
  rw [dist_eq_norm] at s
  cases e
  · rw [length_comm] at s
    exact Pin.of_wide p l.symm s h.symm.short h.right
  exact Pin.of_wide p l s h.short h.left

theorem shorter (S : Sample R3 χ) (i : Finset S.label) (x y : S.label) (e : Bool) :
    ShortPairs.length S i (head e x y) (head (!e) x y) = ShortPairs.length S i x y := by
  cases e
  · exact length_comm _ _ _ _
  rfl

theorem short_test (p : ShortPairs.Setup S a t K) (steps : 1000000000*K ≤ R)
    (h : ∀ ⦃i x y⦄, S.Hit i x y → F x y → Wide S a K i x y) (enough : 4 ≤ m) :
    Test S π₀ name F (ShortPairs.length S) R m n₀ := by
  intro G sub O n W₀ e size u
  apply Price.empty
  intro x y g
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,by omega⟩
  let k : Fin n := ⟨2,by omega⟩
  let l : Fin n := ⟨3,by omega⟩
  have b (z) := (h (u.hit g z) (sub g)).pin p (u.hit g z) (u.small g z)
  have step {a b} (r : a < b) :
      1000000000*K*ShortPairs.length S (W₀ a x y) (head e x y) (head (!e) x y) ≤
        ShortPairs.length S (W₀ b x y) (head e x y) (head (!e) x y) := by
    rw [shorter,shorter]
    exact (mul_le_mul_of_nonneg_right steps (length_pos (u.hit g a)).le).trans (u.grow g g r)
  apply four p (b i) (b j) (b k) (b l) _ (step (by exact Nat.lt_succ_self _ : j < k))
    (step (by exact Nat.lt_succ_self _ : k < l))
  linarith only [step (by exact Nat.zero_lt_succ _ : i < j),mul_pos p.pos (b i).pos]

end
end Voronoi.TwoScales
