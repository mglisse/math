import Voronoi.Fine.Witness
import Voronoi.Depot.Coarse

/-!
# What is available before looking for a return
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
variable {t : ι → γ}

/-- Both coarse nodes and a fine short record have been obtained.
The test for a nearby normal may still use the original family. -/
structure Ready (I : Finset ι) (a : Trio ι α) (p q d s : ι → γ)
    (G : ι → Prop) (f : ι → β) (h K N : ℕ) : Prop where
  ok : a.Valid I
  size : I.card ≤ 2^h
  above : ∀ i ∈ I, p i ≤ q i
  low : ∀ i ∈ I, q i ≤ s i
  last : ∀ i ∈ I, s i ≤ d i
  short : units I a.short s ≤ K
  long : ∀ c, units I (a.long c) p ≤ K
  single : a.Local I f N
  useWitness : ∀ J ⊆ I, (∀ i ∈ J, G i) → ∀ m, units J a.short f ≤ K*m →
    J.card ≤ K*(3*(1+m)*fee N)

omit [Fintype α] in
theorem Ready.sub (z : Ready I a p q d s G f h K N) (u : J ⊆ I) :
    Ready J a p q d s G f h K N :=
  ⟨z.ok.sub u,(card_le_card u).trans z.size,fun _ m => z.above _ (u m),
    fun _ m => z.low _ (u m),fun _ m => z.last _ (u m),
    (units_sub u _ _).trans z.short,fun c => (units_sub u _ _).trans (z.long c),
    z.single.sub u,fun _ v => z.useWitness _ (v.trans u)⟩

def expense (N : ℕ) := initial N + volume N*before N

theorem expense_small {u : ℕ → ℕ} (a : Repetition.Small u) :
    Repetition.Small (fun h => expense (u h)) :=
  (initial_small a).add ((volume_small a).mul (before_small a))

variable [Nonempty γ] [Fintype γ]

/-- At the end of the spatial tests we can overlook a small family
of marks. Every surviving triple has three actual records. -/
theorem obtain_fine (tree : Tree γ F) (ord : Walks w w')
    (valid : a.Valid I) (entry : Stock I a w p r A h K N)
    (start : File I q d a.short w w' K N)
    (top : ∀ i ∈ I, t i ≤ p i) (hi : ∀ i ∈ I, p i ≤ q i) (lo : ∀ i ∈ I, q i ≤ d i)
    (inside : ∀ c, ∀ i ∈ I, A c i ≤ d i) (leaf : ∀ i ∈ I, q i ≤ r i)
    (g : ∀ c, Stretch I (a.long c) t p q r)
    (test : PathTest I t q d a.short w w' h F N)
    (z : Tests I a p q w w' G f h N) (single : a.Local I f N) (travel : a.Local I p N) :
    ∃ J ⊆ I, I.card ≤ K*expense N + J.card ∧
      Ready J a p q d start.cell G f h (K*volume N) N := by
  obtain ⟨U,u,cost,up,prices⟩ := obtain_coarse tree ord valid entry start top hi lo inside g test
  have next (c) := Depot.nearest tree hi leaf (g c)
  have pay : units I a.short start.cell ≤ K*volume N :=
    start.size.trans (by rw [volume,mul_add,mul_one]; exact Nat.le_add_left _ _)
  let P (i) := q i ≤ start.cell i
  let J := U.filter P
  let V := U.filter (fun i => ¬ P i)
  have x : V ⊆ U := filter_subset _ _
  have y : J ⊆ U := filter_subset _ _
  have v := x.trans u
  have j := y.trans u
  have b := higher tree ord start v lo (fun _ m => up _ (x m))
    (fun _ m => (mem_filter.mp m).2) (z.sub v) (valid.sub v)
    ((card_le_card v).trans entry.size) ((units_sub v _ _).trans pay)
    (fun c => (units_sub x _ _).trans (prices c)) (fun c => restricted (next c) v)
    (single.sub v) (travel.sub v)
  have low (i) (m : i ∈ J) : q i ≤ start.cell i := (mem_filter.mp m).2
  have longs (c) := (units_sub y _ _).trans (prices c)
  have small := (card_le_card j).trans entry.size
  refine ⟨J,j,?_,valid.sub j,small,fun _ m => hi _ (j m),low,
    fun _ m => start.last lo (j m),(units_sub j _ _).trans pay,longs,single.sub j,?_⟩
  · have total : J.card + V.card = U.card := card_filter_add_card_filter_not P
    rw [expense,mul_add,←mul_assoc]
    omega
  intro L l has m bands
  exact witness (z.sub j) (valid.sub j) ord.left small low ((units_sub j _ _).trans pay)
    longs (fun c => restricted (next c) j) (single.sub j) l has bands

end
end Voronoi.Fine
