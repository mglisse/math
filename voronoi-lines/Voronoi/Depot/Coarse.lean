import Voronoi.Depot.Start

/-!
# Two lists of actual coarse nodes on the long pairs
-/

namespace Voronoi.Depot

open Finset Timeline Tickets Branches Lanes
open scoped Classical
noncomputable section

variable {α β γ δ ι κ τ ν : Type}
variable {I J : Finset ι} {i j u v : ι}
variable {p q r s : ι → γ} {e : ι → α × α} {k : ι → κ}
variable {f : ι → β} {w w' : γ → τ} {a : Trio ι α}
variable {b n D K L h m F N : ℕ}

variable [PartialOrder γ] [LinearOrder τ]
variable {z : Ends I (w ∘ p) e k n D} {t : ι → γ}
variable {a₀ : Bool → ι → γ} {P : ι → Prop}
variable {d : ι → γ} {start : File I q d a.short w w' K N}
variable [Nonempty γ] [Fintype γ] [Fintype α]

theorem wide_offer (tree : Tree γ F) (ord : Walks w w')
    (start : File I q d e w w' K N) (size : I.card ≤ 2^h)
    (lo : ∀ i ∈ I, q i ≤ d i) (sub : J ⊆ I)
    (upper : ∀ i ∈ J, t i ≤ start.cell i) (top : ∀ i ∈ J, t i ≤ q i)
    (test : PathTest I t q d e w w' h F N) :
    Supply J e t q (fun _ => False) (2*(2*K*N)+K) (N+N+0) := by
  let L := J.filter (fun i => q i ≤ start.cell i)
  have s : L ⊆ J := filter_subset _ _
  have g := s.trans sub
  have v := (test.sub g).lower (fun i m => start.last lo (g m))
  obtain ⟨f⟩ := v.get tree ord ((card_le_card g).trans size) (fun i m => top _ (s m))
    (fun i m => (mem_filter.mp m).2) ((units_sub g _ _).trans start.size)
  apply complete (f.offer ord fun i m => top _ (s m))
    ((units_sub sub _ _).trans start.size)
  exact fun i m z => ⟨upper _ m,start.higher (sub m) (fun k => z (mem_filter.mpr ⟨m,k⟩))⟩

def initial (N : ℕ) :=
  4*(3*(N+N)) +
    (2*(2*N)+1 + 2*(N*2+N*2) + 2*(N*2+N*2)) * (3*(N+N+0+N+N))

def volume (N : ℕ) := N*2+N*2+1

theorem initial_small {u : ℕ → ℕ} (a : Repetition.Small u) :
    Repetition.Small (fun h => initial (u h)) := by
  have x := (Repetition.Small.const 4).mul ((Repetition.Small.const 3).mul (a.add a))
  have b := a.mul (.const 2)
  have c := (Repetition.Small.const 2).mul (b.add b)
  have d := ((Repetition.Small.const 2).mul ((Repetition.Small.const 2).mul a)).add (.const 1)
  exact x.add (((d.add c).add c).mul
    ((Repetition.Small.const 3).mul ((((a.add a).add (.const 0)).add a).add a)))

theorem volume_small {u : ℕ → ℕ} (a : Repetition.Small u) :
    Repetition.Small (fun h => volume (u h)) :=
  ((a.mul (.const 2)).add (a.mul (.const 2))).add (.const 1)

/-- Lanes for the short pairs can start below the finer node or
above it. In either case we can obtain both coarse nodes. -/
theorem obtain_coarse (tree : Tree γ F) (ord : Walks w w')
    (valid : a.Valid I) (entry : Stock I a w p r a₀ h K N)
    (start : File I q d a.short w w' K N)
    (top : ∀ i ∈ I, t i ≤ p i) (hi : ∀ i ∈ I, p i ≤ q i) (lo : ∀ i ∈ I, q i ≤ d i)
    (inside : ∀ c, ∀ i ∈ I, a₀ c i ≤ d i)
    (g : ∀ c, Stretch I (a.long c) t p q r)
    (test : PathTest I t q d a.short w w' h F N) :
    ∃ J ⊆ I, I.card ≤ K*initial N + J.card ∧ (∀ i ∈ J, p i ≤ start.cell i) ∧
      (∀ c, units J (a.long c) p ≤ K*volume N) := by
  obtain ⟨U,s,z,f⟩ := start_inside tree ord valid start hi lo entry.actual entry.listed inside
  have v := entry.sub s
  have u := wide_offer tree ord start entry.size lo s
    (fun i m => (top _ (s m)).trans (f _ m)) (fun i m => (top _ (s m)).trans (hi _ (s m))) test
  obtain ⟨J,y,b,_,price⟩ := coarse tree ord.left (valid.sub s)
    (v.tables tree ord.left) v.listed v.below (fun i m => top _ (s m))
    (fun i m => hi _ (s m)) (fun c => (g c).sub s) u
  refine ⟨J,y.trans s,(z.trans (Nat.add_le_add_left b _)).trans_eq (by unfold initial; ring),
    fun _ m => f _ (y m),fun c => (price c).trans ?_⟩
  rw [volume,mul_add,mul_one]
  exact (le_of_eq (by ring)).trans (Nat.le_add_right _ _)

end
end Voronoi.Depot
