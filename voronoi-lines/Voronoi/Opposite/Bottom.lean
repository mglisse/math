import Voronoi.Opposite.Promote
import Voronoi.TwoScales.Short

/-!
# Five returns suffice when either the width or the direction gap pays
-/

namespace Voronoi.Opposite

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {a t : Finset S.label → ℝ}
open Breadth Paths
open ShortPairs
variable {D₀ : S.label → Prop}

open Copies
variable {β : Type} [Fintype β] {π₀ : β → S.label} {name : S.label → S.label → β}
open TwoScales

structure Inner (S : Sample R3 χ) (a : Finset S.label → ℝ) (K : ℝ)
    (i : Finset S.label) (x y : S.label) : Prop where
  short : 1000000000*K*ShortPairs.length S i x y ≤ S.d i
  thin : 100*a i ≤ 1
  hit : S.Hit i x y
  left : Covered S a i x y
  right : Covered S a i y x

theorem Inner.visit {e : Bool} (h : Inner S a K i x y)
    (s : Small S O (ShortPairs.length S i x y) i (head e x y)) :
    Visit S a K O i (head e x y) (head (!e) x y) := by
  unfold TwoScales.Small at s
  rw [dist_eq_norm] at s
  cases e
  · rw [length_comm] at s
    exact ⟨h.hit.symm,s,by rw [length_comm]; exact h.short,h.thin,h.right⟩
  exact ⟨h.hit,s,h.short,h.thin,h.left⟩

theorem short_test (p : ShortPairs.Setup S a t K) (steps : 1000000000000*K ≤ R)
    (h : ∀ ⦃i x y⦄, S.Hit i x y → F x y → Inner S a K i x y) (enough : 5 ≤ m) :
    TwoScales.Test S π₀ name F (ShortPairs.length S) R m n₀ := by
  intro G sub O n W₀ e size u
  apply Price.empty
  intro x y g
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,by omega⟩
  let k : Fin n := ⟨2,by omega⟩
  let l : Fin n := ⟨3,by omega⟩
  let l' : Fin n := ⟨4,by omega⟩
  have b (z) := (h (u.hit g z) (sub g)).visit (u.small g z)
  have step {a b} (r : a < b) :
      1000000000000*K*ShortPairs.length S (W₀ a x y) (head e x y) (head (!e) x y) ≤
        ShortPairs.length S (W₀ b x y) (head e x y) (head (!e) x y) := by
    rw [shorter,shorter]
    exact (mul_le_mul_of_nonneg_right steps (length_pos (u.hit g a)).le).trans (u.grow g g r)
  have use {a b₀} (r : a < b₀) := (b a).promote p (b b₀)
    (by linarith only [step r,mul_le_mul_of_nonneg_right p.big (length_pos (b a).hit).le])
  have short {a b₀} (r : a < b₀) :
      1000000000*K*ShortPairs.length S (W₀ a x y) (head e x y) (head (!e) x y) ≤
        ShortPairs.length S (W₀ b₀ x y) (head e x y) (head (!e) x y) := by
    linarith only [step r,mul_pos p.pos (length_pos (b a).hit)]
  have ij : i < j := Nat.zero_lt_succ _
  have jk : j < k := Nat.lt_succ_self _
  have kl : k < l := Nat.lt_succ_self _
  have ll : l < l' := Nat.lt_succ_self _
  exact ShortPairs.four p (use ij) (use jk) (use kl) (use ll)
    (by linarith only [short ij,mul_pos p.pos (length_pos (b i).hit)]) (short jk) (short kl)

end
end Voronoi.Opposite
