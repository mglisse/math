import Voronoi.WalkSteps.Transit

/-!
# Inserting observations at the intermediate steps of a walk
-/

namespace Voronoi.WalkSteps

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder Breadth Synchrony
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {S : Sample R3 χ} {x y z : S.label}
variable {c ε η J s : ℝ} {w : Finset S.label → ℝ}
variable {F G : S.label → S.label → Prop} {n m k l : ℕ}
variable {i j : Fin n} {U W E : Finset (S.label × S.label)} {e f : S.label × S.label}
variable {d₀ : LocalSteps S c ε η J s w F n}

theorem along (d : LocalSteps S c ε η J s w F n) (sub : ∀ a ∈ E, F a.1 a.2)
    (p : OffsetWalks.Steps E e l f) (time : i.val+l < j.val)
    (a : F e.1 e.2) (b : F f.1 f.2) :
    Reading.Separated c d.V (takeAt d i ⟨e,a⟩) (takeAt d j ⟨f,b⟩) := by
  induction p generalizing j with
  | start =>
    exact incident d (by simpa only [Nat.add_zero,← Fin.lt_def] using time) (.inl rfl)
  | @next l f g p h _ ih =>
    let t : Fin n := ⟨i.val+l+1,by omega⟩
    have low : i.val+l < t.val := Nat.lt_succ_self _
    have high : t < j := Fin.lt_def.mpr (by unfold t; dsimp; omega)
    exact trans d.setup.pos (ih low (sub f p.last)) (incident d high h)

def Spaced (t : Fin m → Fin n) (l : ℕ) :=
  ∀ ⦃i j⦄, i < j → (t i).val+l < (t j).val

theorem Spaced.inc {t : Fin m → Fin n} (p : Spaced t l) : StrictMono t :=
  fun _ _ h => Fin.lt_def.mpr (lt_of_le_of_lt (Nat.le_add_right ..) (p h))

def graph {β : Type} (W : Finset (β × β)) (x y : β) := (x,y) ∈ W

theorem labels_le (S : Sample R3 (some k)) (W : Finset (S.label × S.label)) :
    (LocalFrames.labels S (graph W)).card ≤ 2*W.card := by
  have sub : LocalFrames.labels S (graph W) ⊆ W.image Prod.fst ∪ W.image Prod.snd := by
    intro x h
    obtain ⟨y,e|e⟩ := LocalFrames.mem.mp h
    · exact mem_union_left _ (mem_image_of_mem Prod.fst (show (x,y) ∈ W from e))
    exact mem_union_right _ (mem_image_of_mem Prod.snd (show (y,x) ∈ W from e))
  rw [two_mul]
  exact (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add card_image_le card_image_le))

end
end Voronoi.WalkSteps
