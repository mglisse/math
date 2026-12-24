import Voronoi.Depot.Coarse

/-!
# One test for the order of the fine cells and the order on directions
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

/-- A color is determined on each long pair in a cell. On a
fixed long pair with the same tag the different cells are incomparable. -/
structure Cells (I : Finset ι) (a : Trio ι α) (q : ι → γ) (w : γ → τ)
    (k : ι → κ) (f : ι → β) (h N : ℕ) : Prop where
  graph : ∃ b D, Allowed h N b D ∧ ∀ c, Recurs I (w ∘ q) (a.long c) k b D
  sep : ∀ c, ∀ ⦃i⦄, i ∈ I → ∀ ⦃j⦄, j ∈ I →
    a.long c i = a.long c j → k i = k j → q i ≤ q j → q i = q j
  fix : ∀ c, ∀ ⦃i⦄, i ∈ I → ∀ ⦃j⦄, j ∈ I →
    a.long c i = a.long c j → k i = k j → q i = q j → f i = f j

theorem Cells.sub (z : Cells I a q w k f h N) (s : J ⊆ I) :
    Cells J a q w k f h N := by
  obtain ⟨b,D,y,t⟩ := z.graph
  exact ⟨⟨b,D,y,fun c => (t c).sub s⟩,
    fun c _ i _ j => z.sep c (s i) (s j),fun c _ i _ j => z.fix c (s i) (s j)⟩

omit [PartialOrder γ] in
theorem finer {g : ι → ν} (z : Recurs I (w ∘ q) e k b D)
    (knows : ∀ ⦃i⦄, i ∈ I → ∀ ⦃j⦄, j ∈ I → e i = e j → g i = g j → k i = k j) :
    Recurs I (w ∘ q) e g b D :=
  fun E r m t d => z E r m t (fun i j a => knows (m i a) (m j a)
    ((t i a).trans (t j a).symm) (d i j a))

def fee (N : ℕ) := (1+2*(N+N)+2*(N+N))*(3*(N+N+N)) + (1+N+N)*N

theorem fee_small {d : ℕ → ℕ} (u : Repetition.Small d) :
    Repetition.Small (fun h => fee (d h)) := by
  have x := (Repetition.Small.const 2).mul (u.add u)
  have y := Repetition.Small.const 1
  exact (((y.add x).add x).mul ((Repetition.Small.const 3).mul ((u.add u).add u))).add
    (((y.add u).add u).mul u)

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
    obtain ⟨R⟩ := ends sz l.1 (runs c) (finer (t c) (know c))
    exact R.larger (Nat.mul_le_mul l.2.1 (size c)) l.2.2
  exact (by_color ok ord lo use₀ price tables
    (fun c _ m _ n a b => z.sep c m n a (know c m n a b))
    (fun c _ m _ n a b => z.fix c m n a (know c m n a b))
    local₀).trans_eq (by unfold fee; ring)

end
end Voronoi.Fine
