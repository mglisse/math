import Voronoi.MovingPairs.Slice

/-!
# Strict witnesses crossing a fixed plane
-/

namespace Voronoi.MovingPairs

open Finset LinearSlice Exponent Nearest LiftedSlice Log.Wall Reach Exponent.Count Short
open scoped Classical
noncomputable section

variable {α β : Type} {b n m k q l h J : ℕ}
variable {X Y P Q U W D : R3} {p a z H r t : ℝ} {M : Site R3}
variable {A : α → Site R3} {V : Finset α} {s : α → Bool} {i j c d : α}
variable {f : View}
variable {F T : α → α → Prop} {left : α → Prop} {L R B : Fin b → ℝ}
variable {n₀ m₀ : ℕ}

open Log Log.Sweep

abbrev Options (n₀ : ℕ) := Bool × Fin n₀

def panels (n₀ m J : ℕ) := MovingCuts.layers (Options n₀) (Log.loss m) J

def planes (n₀ m₀ m b J : ℕ) :=
  MovingCuts.cost (Options n₀) b (Log.loss m) J m₀ +
  MovingCuts.cost (Options n₀) b (Log.loss m) J m₀

variable {G : Gate R3} {Z : Wall R3} {L H : Fin b → ℝ}
variable [Fintype α] [DecidableEq α]

theorem finish (supply : PlaneCuts.Supply n₀ m₀) (codes : Gate.Codes R3 m) (sk : Skew A)
    (size : (Fintype.card α)^4 ≤ 2^h) (cap : 2^h ≤ Towers.tower J)
    (big : panels n₀ m J ≤ b)
    (lr : ∀ ⦃x y⦄, F x y → left x ∧ ¬left y)
    (ord : ∀ ⦃i j⦄, i < j → H i < L j)
    (pass : ∀ ⦃x y⦄, F x y → ∀ t, ∃ X, Step G A V s x y X (L t) (H t)) :
    Sparse univ F q (planes n₀ m₀ m b J) := by
  let v (e : Edges F) := e.val.1
  let w (e : Edges F) := e.val.2
  have simple : Function.Injective (fun e => (v e,w e)) :=
    fun _ _ g => Subtype.ext g
  choose X g using fun t (e : Edges F) => pass e.property t
  have card : (Fintype.card (Edges F))^2 ≤ 2^h := by
    refine le_trans (Nat.pow_le_pow_left (Fintype.card_subtype_le _) 2) ?_
    rw [Fintype.card_prod,← sq,← pow_mul]
    exact size
  have a := MovingCuts.step_bound supply codes sk simple ord g card cap (by rwa [Fintype.card_fin])
  rw [Fintype.card_fin] at a
  exact a.sparse lr (fun i j e => ⟨⟨(i,j),e⟩,mem_univ _,rfl,rfl⟩)

end
end Voronoi.MovingPairs
