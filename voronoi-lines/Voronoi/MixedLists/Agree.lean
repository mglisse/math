import Voronoi.MixedLists.Series
import Voronoi.HighLists.Agree

/-!
# Choosing an origin and pole for each small graph
-/

namespace Voronoi.MixedLists

open Finset Exponent Exponent.Count Exponent.Nearest MixedBlocks
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K D A c M H R C B η δ ξ : ℝ} {i j : Fin n} {t : Fin b ↪o Fin n}
variable {U N O P Q : R3} {σ : Bool → Bool}
variable {I I' : Finset S.label} {l l' : S.label}
variable {G : TestGraph S 0} {r s : Fin (S.k+2)}

open CoreTable GraphCopies LocalLists PlaneCopies Compression
variable {T : Table S Z n}

def Lines (T : Table S Z n) (F : Finset Z) (ξ : ℝ) :=
  ∀ a, ∀ e ∈ F, ∀ f ∈ F, ‖(S.L (T.label e a)).u-(S.L (T.label f a)).u‖ ≤ ξ/2

def radius (S : Sample R3 (some d)) (O N : R3) (I : Finset S.label) :=
  (S.inUnits O one_pos).rad N I

def Agree (T : Table S Z n) (F : Finset Z) (C c η δ ξ B : ℝ) (b : ℕ) :=
  ∃ (O N U : R3) (t : Fin b → Fin n), ‖N‖ = 1 ∧
    (∀ e ∈ F, ∀ i, Look (S.inUnits O one_pos) (T.X (t i) e)
      (T.l e).1 (T.l e).2 N U C c η δ ξ) ∧
    ∀ ⦃i j⦄, i < j → ∀ e ∈ F, ∀ f ∈ F,
      B*radius S O N (T.X (t i) e) < radius S O N (T.X (t j) f)

theorem Lines.sub (a : Lines T E ξ) (sub : F ⊆ E) : Lines T F ξ :=
  fun _ _ m _ l => a _ _ (sub m) _ (sub l)

end
end Voronoi.MixedLists
