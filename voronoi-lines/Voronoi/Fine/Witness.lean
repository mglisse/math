import Voronoi.Fine.Short

/-!
# The two uses of a witness for a small turn
-/

namespace Voronoi.Fine

open Depot Finset Timeline Tickets Branches Lanes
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

/-- The spatial motion argument is applied only on the indicated
subfamily. High starts with no witness use the short graph instead. -/
structure Tests (I : Finset ι) (a : Trio ι α) (p q : ι → γ) (w w' : γ → τ)
    (G : ι → Prop) (f : ι → β) (h N : ℕ) : Prop where
  first : ∀ J ⊆ I, (∀ i ∈ J, G i) → Cells J a q w p f h N
  second : ∀ J ⊆ I, (∀ i ∈ J, G i) → Cells J a q w' p f h N
  short : ∀ J ⊆ I, (∀ i ∈ J, ¬ G i) → ∀ r : ι → γ,
    (∀ i ∈ J, p i ≤ r i ∧ r i ≤ q i) →
    ∃ b D, Allowed h N b D ∧ Depot.Repeated J p r a.short w b D

theorem Tests.sub (u : Tests I a p q w w' G f h N) (s : J ⊆ I) :
    Tests J a p q w w' G f h N :=
  ⟨fun _ m => u.first _ (m.trans s),fun _ m => u.second _ (m.trans s),
    fun _ m => u.short _ (m.trans s)⟩

/-- After counting all short pairs with their bands, a witness is
enough on the whole remaining family with fine records. -/
theorem witness (z : Tests I a p q w w' G f h N) (ok : a.Valid I)
    (ord : Traversal w) (sz : I.card ≤ 2^h) (lo : ∀ i ∈ I, q i ≤ r i)
    (price : units I a.short r ≤ K) (size : ∀ c, units I (a.long c) p ≤ K)
    (next : ∀ c, Nearest I (a.long c) p q)
    (local₀ : a.Local I f N) (sub : J ⊆ I) (has : ∀ i ∈ J, G i)
    (bands : units J a.short f ≤ K*m) :
    J.card ≤ K*(3*(1+m)*fee N) := by
  have b : K ≤ K*(1+m) := by rw [mul_add,mul_one]; omega
  have g : K*m ≤ K*(1+m) := Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
  exact (from_record (z.first _ sub has) (ok.sub sub) ord ((card_le_card sub).trans sz)
    (fun _ x => lo _ (sub x)) ((units_sub sub _ _).trans (price.trans b)) (bands.trans g)
    (fun c => (units_sub sub _ _).trans ((size c).trans b))
    (fun c => restricted (next c) sub) (local₀.sub sub)).trans_eq (by ring)

def before (N : ℕ) := 3*fee N + 3*fee N + 2*shortCost N

theorem before_small {d : ℕ → ℕ} (u : Repetition.Small d) :
    Repetition.Small (fun h => before (d h)) := by
  have a := (Repetition.Small.const 3).mul (fee_small u)
  exact (a.add a).add ((Repetition.Small.const 2).mul (short_small u))

variable [Fintype γ]

/-- At the higher starts we have no count of short pairs with
bands. We use the direction supplied by the initial short path. -/
theorem higher (tree : Tree γ F) (ord : Walks w w')
    (start : File U q d a.short w w' m N) (s : I ⊆ U) (low : ∀ i ∈ U, q i ≤ d i)
    (top : ∀ i ∈ I, p i ≤ start.cell i) (above : ∀ i ∈ I, ¬q i ≤ start.cell i)
    (z : Tests I a p q w w' G f h N) (ok : a.Valid I) (sz : I.card ≤ 2^h)
    (price : units I a.short start.cell ≤ K) (size : ∀ c, units I (a.long c) p ≤ K)
    (next : ∀ c, Nearest I (a.long c) p q)
    (local₀ : a.Local I f N) (travel : a.Local I p N) :
    I.card ≤ K*before N := by
  rw [before,mul_add,mul_add]
  apply Fine.split G
  · intro J r₀ v
    exact (high start (r₀.trans s) low (fun _ m => above _ (r₀ m)) (z.first _ r₀ v)
      (z.second _ r₀ v) (ok.sub r₀) ord ((card_le_card r₀).trans sz)
      ((units_sub r₀ _ _).trans price) (fun c => (units_sub r₀ _ _).trans (size c))
      (fun c => restricted (next c) r₀) (local₀.sub r₀)).trans_eq (by ring)
  intro J r₀ v
  exact (lacking tree ord.left (ok.sub r₀) ((card_le_card r₀).trans sz)
    (fun _ m => top _ (r₀ m)) ((units_sub r₀ _ _).trans price)
    (fun c => (units_sub r₀ _ _).trans (size c))
    (z.short _ r₀ v start.cell (fun i m =>
      ⟨top _ (r₀ m),start.higher (s (r₀ m)) (above _ (r₀ m))⟩))
    (travel.sub r₀)).trans_eq (by ring)

end
end Voronoi.Fine
