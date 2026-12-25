import Voronoi.RadialKeys.Split

/-!
# Count the two kinds of displacement together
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

def slots (x y : ℕ) := Fintype.card Bool * (x+y+1) + 1

def price (x y u v : ℕ) := LocalTilt.price (slots x y) (Fintype.card Bool) (u+v)

variable {j' : ℕ}

theorem test (key : Keys S w η B p) (g : 1 ≤ G) (s : 1000*B*G ≤ K) (h₀ : 1 ≤ ε*G)
    (x : ShortTest S w h L b J G) (y : LongTest S h L m j' ε) :
    Test S.M p h L (2*slots b m) (price b m J j') K := by
  intro Z β _ V E T size r
  obtain ⟨f,u⟩ := CoreTable.spaced (le_refl (2*slots b m))
  have sz : Fintype.card Bool * (b+m+1) < slots b m := Nat.lt_succ_self _
  refine LocalTilt.layers (fun e i => Fits w p T e (f i)) ?_ (Nat.succ_pos _) sz ?_
  · intro e l i
    by_cases v : Far w p T e (f i)
    · exact ⟨true,v⟩
    exact ⟨false,v⟩
  intro F sub t a fit
  rcases split key g s (r.sub sub) h₀ (u.sub t).1 a fit with q|q
  · exact Log.Cut.Overlap.Thin.mono (x size q (by omega)) (Nat.le_add_right ..)
  exact Log.Cut.Overlap.Thin.mono (y size q (by omega)) (Nat.le_add_left ..)

variable {x y u v : ℕ → ℕ}

theorem poly (a : Rate .height 0 x) (b : Rate .height 0 y) :
    Rate .height 0 (fun h => slots (x h) (y h)) :=
  ((Rate.const _).mul ((a.add b).add (.const 1))).add (.const 1)

theorem single (a : Rate .height 0 x) (b : Rate .height 0 y)
    (c : Rate .height 1 u) (f : Rate .height 1 v) :
    Rate .height 1 (fun h => price (x h) (y h) (u h) (v h)) :=
  (((poly a b).exp 2).mul (.const _)).mul (c.add f)

end
end Voronoi.RadialKeys
