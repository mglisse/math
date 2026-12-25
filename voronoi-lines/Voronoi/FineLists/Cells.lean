import Voronoi.FineLists.Coarse

/-!
# Fine cells with local graph tests on the long pairs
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

/-- A color is determined on each long pair in a cell. On a
fixed long pair with the same tag the different cells are incomparable. -/
structure Cells (I : Finset ι) (a : Trio ι α) (q : ι → γ) (w : γ → τ)
    (k : ι → κ) (f : ι → β) (h N : ℕ) : Prop where
  graph : ∃ b D, RunLists.Cost 0 h b D N ∧ ∀ c, RunLists.Test I (w ∘ q) (a.long c) (fun i j => k i = k j) h b D
  sep : ∀ c, ∀ ⦃i⦄, i ∈ I → ∀ ⦃j⦄, j ∈ I →
    a.long c i = a.long c j → k i = k j → q i ≤ q j → q i = q j
  fix : ∀ c, ∀ ⦃i⦄, i ∈ I → ∀ ⦃j⦄, j ∈ I →
    a.long c i = a.long c j → k i = k j → q i = q j → f i = f j

omit [Fintype α] in
theorem Cells.sub (z : Cells I a q w k f h N) (s : J ⊆ I) :
    Cells J a q w k f h N := by
  obtain ⟨b,D,y,t⟩ := z.graph
  exact ⟨⟨b,D,y,fun c => RunLists.Test.sub (t c) s⟩,
    fun c _ i _ j => z.sep c (s i) (s j),fun c _ i _ j => z.fix c (s i) (s j)⟩

theorem Cells.count {tag : Bool → ι → ν} (z : Cells I a q w k f h N)
    (ok : a.Valid I) (ord : Traversal w) (sz : I.card ≤ 2^h) (lo : ∀ i ∈ I, q i ≤ r i)
    (use₀ : Supply I a.short (w ∘ q) (w ∘ r) P K N)
    (price : ∀ J ⊆ I, (∀ i ∈ J, ¬ P i) → units J a.short f ≤ K)
    (size : ∀ c, units I (a.long c) (tag c) ≤ K)
    (runs : ∀ c, RunsOf I (w ∘ q) (a.long c) (tag c))
    (know : ∀ c, ∀ ⦃i⦄, i ∈ I → ∀ ⦃j⦄, j ∈ I →
      a.long c i = a.long c j → tag c i = tag c j → k i = k j)
    (local₀ : a.Local I f N) :
    I.card ≤ K*fee N := by
  obtain ⟨b,D,l,t⟩ := z.graph
  have tables (c) : Nonempty (Ends I (w ∘ q) (a.long c) (tag c) (N*K) N) := by
    exact RunLists.Test.ends (t c) sz l (runs c) (fun _ m _ n => know c m n) (size c)
  exact (by_color ok ord lo use₀ price tables
    (fun c _ m _ n a b => z.sep c m n a (know c m n a b))
    (fun c _ m _ n a b => z.fix c m n a (know c m n a b))
    local₀).trans_eq (by unfold fee; ring)

end
end Voronoi.FineLists
