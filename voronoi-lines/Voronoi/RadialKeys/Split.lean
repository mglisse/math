import Voronoi.RadialKeys.Short
import Voronoi.RadialKeys.Long

/-!
# The two tests at variable diameters
-/

namespace Voronoi.RadialKeys

open Finset Exponent Exponent.Count Exponent.Nearest Compression ContactOrder LocalKeys TurnKeys GraphCopies PlaneCopies Tier
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c M H R : ℝ} {i j : Fin n} {t : Fin b ↪o Fin n}
variable {T : Rows S.label Z n} {U N O P Q : R3} {σ : Bool → Bool}
variable {I I' : Finset S.label} {l l' : S.label}
variable {p : Finset S.label → R3 × ℝ} {w : Finset S.label → ℝ} {Y : Z → R3}
variable {B η ε C : ℝ} {T' : CoreTable.Table S Z n}

def ShortTest (S : Sample R3 (some d)) (w : Finset S.label → ℝ)
    (h L n J : ℕ) (G : ℝ) :=
  ∀ {Z β : Type} [Fintype Z] {m : ℕ} {T : CoreTable.Table S Z m} {V : Bool → Z → β}
    {E : Finset Z} {Y : Z → R3}, Size Z h → Series T V E L w Y G → n ≤ m → ThinAt V E J

def LongTest (S : Sample R3 (some d)) (h L n J : ℕ) (ε : ℝ) :=
  ∀ {Z β : Type} [Fintype Z] {m : ℕ} {T : CoreTable.Table S Z m} {V : Bool → Z → β}
    {E : Finset Z} {Y : Z → R3}, Size Z h →
    RadialMoves.Moves T V E L Y ε → n ≤ m → ThinAt V E J

def Fits (w : Finset S.label → ℝ) (p : Finset S.label → R3 × ℝ)
    (T : Rows S.label Z n) (e : Z) (i : Fin n) (a : Bool) :=
  if a then Far w p T e i else ¬ Far w p T e i

variable (key : Keys S w η B p) (g : 1 ≤ G) (s : 1000*B*G ≤ K)
    (r : Gaps S.M p T V E L K)
include key g s r

theorem split (h₀ : 1 ≤ ε*G)
    (v : ∀ i, 0 < (t i).val) (a : Bool) (fit : ∀ e ∈ E, ∀ i, Fits w p T e (t i) a) :
    Series (table S (T.pick t)) V E L w (anchor p T) G ∨
      RadialMoves.Moves (table S (T.pick t)) V E L (anchor p T) ε := by
  cases a
  · exact .inl (short key g s (r.pick t)
      (fun _ m i => initial (T:=T) (i:=t i) key g s r m (v i)) fit)
  exact .inr (long key g s (r.pick t) h₀
    (fun _ m i _ l => lower (T:=T) (i:=t i) key g s r m (v i) (fit _ m i) l))

end
end Voronoi.RadialKeys
