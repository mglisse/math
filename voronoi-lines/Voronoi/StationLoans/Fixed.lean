import Voronoi.StationLoans.Box

/-!
# Increasing radius bands give the comparisons inside one box
-/

namespace Voronoi.StationLoans

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies PlaneCopies Compression ContactOrder RaySteps StationRows LocalKeys Tier Budget
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c M H R : ℝ} {i j l l' : Fin n} {t : Fin b ↪o Fin n}
variable {T : Table S Z n} {Y : Z → R3} {U N O P Q : R3} {σ : Bool → Bool}
variable {B η ε C μ δ ξ : ℝ} {I I' : Finset S.label} {r r' : S.label}
variable {P₀ : Stations.Data S.label} {τ ρ : Bool}
variable {t₀ : Fin b → Fin n} {J₀ : ℕ}
variable {p : Finset S.label → R3 × ℝ} {M₀ : Finset (Finset S.label)}
variable {T' : LocalKeys.Rows S.label Z n}

variable (cfg : Setup d b J H G δ) (pc : c ≤ δ) (v₀ : Loans S P₀ c ε η R)

include cfg pc v₀

theorem fixed {T : Table S Z (StationSlots.slots b)} (q : Seen T V E L)
    (box : CourseBand.Box S P₀.diam H)
    (ord : ∀ a, ∀ e ∈ E, ∀ z ∈ E, V a e = V a z →
      ∀ i j, i < j → Guard.band S (T.X i e) < Guard.band S (T.X j z))
    (sgn : ∀ e ∈ E, ∀ i, P₀.code (T.X i e) (T.l e).1 = τ) :
    ThinAt V E (StationSlots.localCost b J L) := by
  let Y := fun e => T.Q e false
  have p : StationRows.Window T V E L P₀ Y c ε η R H τ := by
    refine ⟨q,v₀.toBoard,cfg.big,sgn,?_,?_,?_⟩
    · intro e z w i j
      have x := q.outer _ w.root i
      have y := q.core _ w.last
      exact box.near _ x.mem _ x.left _ y.mem _ y.left _ (q.outer _ w.last j).mem
    · intro e z w j o
      have x := q.core _ w.root
      have y := q.core _ w.last
      have a : T.label e o ∈ T.C e := by
        cases o
        · exact x.left
        exact x.right
      exact box.near _ x.mem _ a _ y.mem _ y.left _ (q.outer _ w.last j).mem
    intro a e m z u h i j lt
    exact .inr (v₀.bands _ (q.outer _ m i).mem _ (q.outer _ u j).mem (ord _ _ m _ u h _ _ lt))
  apply StationSlots.both cfg pc p
  intro e m z u _ i j
  have x := q.outer _ m i
  have y := q.outer _ u j
  have h : StationBands.len T i e ≤ S.d (T.X i e) := (S.s.mark _ x.mem).spread _ x.right _ x.left
  exact (mul_le_mul (by linarith only [cfg.big] : 100000 ≤ H) h dist_nonneg
    (by linarith only [cfg.big])).trans (box.small _ x.mem _ y.mem)

end
end Voronoi.StationLoans
