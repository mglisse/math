import Voronoi.FineLists.Starts
import Voronoi.FineLists.Short

/-!
# Counting marks with no witness in the short graph
-/

namespace Voronoi.FineLists

open Finset Depot Timeline Tickets Branches Lanes
open scoped Classical
noncomputable section

variable {α β γ δ ι κ τ ν : Type}
variable {I J : Finset ι} {i j u v : ι}
variable {p q r s : ι → γ} {e : ι → α × α} {k : ι → κ}
variable {f : ι → β} {w w' : γ → τ} {a : Trio ι α}
variable {b n D K L h m F N : ℕ}

variable [PartialOrder γ] [LinearOrder τ] [Fintype α]
variable {P : ι → Prop} {d : ι → γ} {tag : Bool → ι → κ}
variable {U : Finset ι} {G : ι → Prop} {A : Bool → ι → γ}
variable {t : ι → γ} {C : ι → ι → Prop} {a₀ : Bool → ι → γ}
variable {R : ι → ι → Prop} {B : ℕ}
open Fine (map_record shortCost transform served split restricted fee Ready expense before)

variable [Fintype γ]

/-- Every repeated edge has all its starts in the finest tested
coarse cell. Thus the remaining graph test is a spatial one. -/
theorem lacking (tree : Tree γ F) (ord : Traversal w)
    (ok : a.Valid I) (sz : I.card ≤ 2^h)
    (high : ∀ i ∈ I, p i ≤ r i)
    (price : units I a.short r ≤ K) (long : ∀ c, units I (a.long c) p ≤ K)
    (test : ∃ b D, RunLists.Cost 0 h b D N ∧ PairLists.Repeated I p r a.short w h b D)
    (local₀ : a.Local I p N) :
    I.card ≤ 2*K*shortCost N := by
  obtain ⟨b,D,y,x⟩ := test
  exact short ok sz y ((cheap tree high a.short).trans (Nat.mul_le_mul_left 2 price))
    (fun c => (map_record ..).trans ((long c).trans (by omega)))
    ((runs tree ord high a.short).unique y.big) x
    (fun _ _ _ n _ eq => Lanes.shared high n eq.symm) (transform local₀ ord)

end
end Voronoi.FineLists
