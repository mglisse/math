import Voronoi.FineLists.Cells

/-!
# Paying for names and directions in the fine cells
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

/-- At each long edge a nearer listed ancestor would contradict
the separation of diameters. The nearest one is therefore the right tag. -/
theorem named (z : Cells I a q w p f h N) (ok : a.Valid I)
    (ord : Traversal w) (sz : I.card ≤ 2^h) (lo : ∀ i ∈ I, q i ≤ r i)
    (use₀ : Supply I a.short (w ∘ q) (w ∘ r) P (3*K) N)
    (price : ∀ J ⊆ I, (∀ i ∈ J, ¬ P i) → units J a.short f ≤ 3*K)
    (size : ∀ c, units I (a.long c) p ≤ K)
    (next : ∀ c, Nearest I (a.long c) p q)
    (local₀ : a.Local I f N) :
    I.card ≤ 3*K*fee N :=
  z.count (tag:=fun c => Lanes.count I (a.long c) p q w) ok ord sz lo use₀ price
    (fun c => (count_cost ..).trans (Nat.mul_le_mul_left 3 (size c)))
    (fun _ => count_runs ord _ _ _ _)
    (fun c _ m _ n eq b => Lanes.nearest ord (next c) m n eq b) local₀

/-- Counting from a paid record on the short pair. -/
theorem from_record (z : Cells I a q w p f h N) (ok : a.Valid I)
    (ord : Traversal w) (sz : I.card ≤ 2^h) (lo : ∀ i ∈ I, q i ≤ r i)
    (short : units I a.short r ≤ K) (bands : units I a.short f ≤ K)
    (size : ∀ c, units I (a.long c) p ≤ K)
    (next : ∀ c, Nearest I (a.long c) p q)
    (local₀ : a.Local I f N) :
    I.card ≤ 3*K*fee N := by
  have b : K ≤ 3*K := by omega
  have point := stored (p:=w ∘ q) (u₀:=w ∘ r) (q:=w ∘ r)
    (fun i m => ⟨ord.mono (lo _ m),le_rfl⟩) a.short
  exact named z ok ord sz lo
    (point.mono Subset.rfl (A:=fun _ => False) (fun _ _ => id)
      ((map_record ..).trans (short.trans b)) (Nat.zero_le _))
    (fun _ s _ => (units_sub s _ _).trans (bands.trans b)) size next local₀

/-- With one name per long pair, the same count works on the tree
whose leaves are the stored unit vectors. -/
theorem directions (z : Cells I a q w (fun _ => ()) f h N) (ok : a.Valid I)
    (ord : Traversal w) (sz : I.card ≤ 2^h) (lo : ∀ i ∈ I, q i ≤ r i)
    (short : units I a.short r ≤ K) (bands : units I a.short f ≤ K)
    (size : ∀ c, (I.image (a.long c)).card ≤ K)
    (local₀ : a.Local I f N) :
    I.card ≤ K*fee N := by
  have point := stored (p:=w ∘ q) (u₀:=w ∘ r) (q:=w ∘ r)
    (fun i m => ⟨ord.mono (lo _ m),le_rfl⟩) a.short
  exact z.count (tag:=fun _ _ => ()) ok ord sz lo
    (point.mono Subset.rfl (A:=fun _ => False) (fun _ _ => id)
      ((map_record ..).trans short) (Nat.zero_le _))
    (fun _ s _ => (units_sub s _ _).trans bands)
    (fun c => (units_constant ..).trans (size c))
    (fun _ => single_run ..) (fun _ _ _ _ _ _ _ => rfl) local₀

end
end Voronoi.FineLists
