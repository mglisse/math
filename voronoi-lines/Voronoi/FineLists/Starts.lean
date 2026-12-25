import Voronoi.FineLists.Names

/-!
# Orienting the short path in either traversal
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

theorem from_start {out : τ → α → Finset α}
    (z : Cells I a q w p f h N) (ok : a.Valid I)
    (ord : Traversal w) (sz : I.card ≤ 2^h) (up : ∀ i ∈ I, r i ≤ q i)
    (short : units I a.short r ≤ K) (degree : ∀ t a, (out t a).card ≤ N)
    (u : ∀ i ∈ I, Send out (w (r i)) (w (r i)) (w (q i)) (a.short i))
    (size : ∀ c, units I (a.long c) p ≤ K)
    (next : ∀ c, Nearest I (a.long c) p q)
    (local₀ : a.Local I f N) :
    I.card ≤ 3*K*fee N := by
  have g := served ((map_record _ _ _ w).trans short) degree
    (y:=w ∘ q) (fun _ m => ord.mono (up _ m)) u
  refine named z ok ord sz (r:=q) (fun _ _ => le_rfl)
    (g.mono Subset.rfl (A:=fun _ => True) (fun _ _ => id)
      (by omega : 2*K ≤ 3*K) le_rfl) ?_ size next local₀
  intro J _ v
  have d : J = ∅ := eq_empty_iff_forall_notMem.mpr fun _ m => v _ m trivial
  simp [d,units]

/-- Either order can supply the short direction. Use that very
order on the fine nodes when looking up the remaining long pair. -/
theorem high {U : Finset ι} (start : File U q d a.short w w' m N) (sub : I ⊆ U)
    (low : ∀ i ∈ U, q i ≤ d i) (above : ∀ i ∈ I, ¬ q i ≤ start.cell i)
    (x : Cells I a q w p f h N) (y : Cells I a q w' p f h N)
    (ok : a.Valid I) (ord : Walks w w') (sz : I.card ≤ 2^h)
    (short : units I a.short start.cell ≤ K) (size : ∀ c, units I (a.long c) p ≤ K)
    (next : ∀ c, Nearest I (a.long c) p q)
    (local₀ : a.Local I f N) :
    I.card ≤ 3*K*fee N + 3*K*fee N := by
  let P (i) := Send start.out (w (start.cell i)) (w (start.cell i)) (w (q i)) (a.short i)
  have up (i) (m : i ∈ I) := start.higher (sub m) (above i m)
  apply split P
  · intro J s t
    exact from_start (x.sub s) (ok.sub s) ord.left ((card_le_card s).trans sz)
      (fun _ m => up _ (s m)) ((units_sub s _ _).trans short) start.left t
      (fun c => (units_sub s _ _).trans (size c)) (fun c => restricted (next c) s) (local₀.sub s)
  intro J s t
  exact from_start (y.sub s) (ok.sub s) ord.right ((card_le_card s).trans sz)
    (fun _ m => up _ (s m)) ((units_sub s _ _).trans short) start.right
    (fun _ m => (start.traversal ord low (sub (s m)) (above _ (s m))).resolve_left (t _ m))
    (fun c => (units_sub s _ _).trans (size c)) (fun c => restricted (next c) s) (local₀.sub s)

end
end Voronoi.FineLists
