import Voronoi.ShortCore.Growth

/-!
# Placing two blocks of observations and a gap in between
-/

namespace Voronoi.ShortCore

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable Compression ForwardFeet PlaneCopies Tier Towers
open scoped Classical
noncomputable section

variable {d n m b h L J k : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E H : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G c η : ℝ} {i j : Fin n} {r s : Fin (S.k+2)}
variable {T : Table S Z n} {U N : R3} {t : Fin b ↪o Fin n}
variable {c₀ σ ξ : ℝ} {a₁ a₂ : Bool} {B : R3}
variable {M B₀ B₁ : ℕ} {u₀ v₀ : ℕ → ℕ}

def LongAt (T : Table S Z n) (k : ℕ) (e : Z) :=
  ∀ i a, 2^k * T.t e i a ≤ T.D e

def Long (T : Table S Z n) (E : Finset Z) (k : ℕ) := ∀ e ∈ E, LongAt T k e

theorem cuts (l : b+k+m ≤ n) :
    ∃ (f : Fin b ↪o Fin n) (g : Fin m ↪o Fin n), ∀ i j, (f i).val+k < (g j).val := by
  let g (j : Fin m) : Fin n := ⟨b+k+j.val,by omega⟩
  have sm : StrictMono g := fun _ _ h => Nat.add_lt_add_left h _
  refine ⟨Fin.castLEOrderEmb (by omega),OrderEmbedding.ofStrictMono g sm,?_⟩
  intro i j
  change i.val + k < b+k+j.val
  omega

theorem after (P : Plan d η G) (q : Valid T V E L K) (h : G ≤ K) {w : Fin m ↪o Fin n}
    (l : ∀ i j, (t i).val+k < (w j).val)
    (u : e ∈ E) (p : ¬ LongAt (T.pick t) k e) (j : Fin m) :
    (T.pick w).D e ≤ η*(T.pick w).t e j false := by
  unfold LongAt at p
  push Not at p
  obtain ⟨i,a,b⟩ := p
  exact b.le.trans (late P q h u (i:=t i) (j:=w j) (l i j) a false)

end
end Voronoi.ShortCore
