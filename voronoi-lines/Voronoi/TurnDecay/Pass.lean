import Voronoi.TurnDecay.Gap

/-!
# A uniformly spaced selection on the whole graph
-/

namespace Voronoi.TurnDecay

open Finset Exponent
open scoped Classical
noncomputable section

variable {n m b L : ℕ} {Z β : Type} {E F : Finset Z} {V : Bool → Z → β} {e z : Z}
variable {i j k l : Fin n} {a : Bool} {K G M A B R ε δ : ℝ}
variable {P : Fin n → Z → R3} {w : Fin n → Z → ℝ} {t : Fin b ↪o Fin n}

def Falls (V : Bool → Z → β) (E : Finset Z) (w : Fin n → Z → ℝ) (G : ℝ) :=
  ∀ a, ∀ e ∈ E, ∀ z ∈ E, V a e = V a z →
    ∀ i j, i < j → G*w j z ≤ w i e

theorem Falls.pick (p : Falls V E w G) (s : F ⊆ E) (t : Fin b ↪o Fin n) :
    Falls V F (w ∘ t) G :=
  fun _ _ l _ m eq _ _ lt => p _ _ (s l) _ (s m) eq _ _ (t.strictMono lt)

def span (m b : ℕ) := m*b+1

theorem sample (h : span m b ≤ n) (p : 0 < b) :
    ∃ (t : Fin m ↪o Fin n) (k : Fin n), (∀ i, t i < k) ∧
      ∀ ⦃i j⦄, i < j → (t i).val+b ≤ (t j).val := by
  unfold span at h
  let f (i : Fin m) : Fin n := ⟨i.val*b,(Nat.mul_lt_mul_of_pos_right i.isLt p).trans_le (by omega)⟩
  have sm : StrictMono f := fun _ _ lt => Nat.mul_lt_mul_of_pos_right lt p
  refine ⟨OrderEmbedding.ofStrictMono f sm,⟨m*b,h⟩,fun i => Nat.mul_lt_mul_of_pos_right i.isLt p,?_⟩
  intro i j lt
  have y := Nat.mul_le_mul_right b (Nat.succ_le_of_lt (show i.val < j.val from lt))
  rwa [Nat.succ_mul] at y

theorem pass (p : Data V E P w K) (s : Delay K G b) (pb : 0 < b) (h : span m b ≤ n) :
    ∃ t : Fin m ↪o Fin n, Falls V E (w ∘ t) G := by
  obtain ⟨t,k,u,v⟩ := sample h pb
  exact ⟨t,fun _ _ l _ r eq _ _ lt => s p _ _ l _ r eq _ _ _ (v lt) (u _)⟩

end
end Voronoi.TurnDecay
