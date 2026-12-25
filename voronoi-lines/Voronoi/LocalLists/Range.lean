import Voronoi.ShortCore.Sampling
import Voronoi.GraphCopies.Colors

/-!
# Six nearby edges may use their own annuli
-/

namespace Voronoi.LocalLists

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies
open scoped Classical
noncomputable section

variable {d n m b h L J k : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E H : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G c η : ℝ} {i j : Fin n} {r s : Fin (S.k+2)}
variable {T : Table S Z n}
variable {F W : Finset Z} {t : Fin b ↪o Fin n} {δ τ σ R : ℝ} {a₁ a₂ : Bool}

/-- Distances here count changes of edge. The paths witnessing
the bound stay inside the selected set. -/
structure Small (V : Bool → Z → β) (F : Finset Z) : Prop where
  used : F.Nonempty
  size : F.card ≤ 6
  near : ∀ x ∈ F, ∀ y ∈ F, Walk V F x 4 y

/-- All the edges in the selected set use one sequence of annuli. -/
structure Fits (T : Table S Z n) (V : Bool → Z → β) (F : Finset Z)
    (η : ℝ) (A : Annuli n K) : Prop where
  close : ∀ a, ∀ x ∈ F, ∀ y ∈ F, V a x = V a y →
    dist (T.data x a) (T.data y a) ≤ A.core
  range : ∀ x ∈ F, ∀ i o, T.t x i o ∈ Set.Icc (A.lo i) (A.hi i)
  gap : ∀ i, A.core ≤ η * A.lo i
  long : ∀ x ∈ F, ∀ i, A.hi i ≤ η * T.D x

structure Ready (T : Table S Z n) (V : Bool → Z → β) (E : Finset Z)
    (L : ℕ) (K η : ℝ) : Prop extends Valid T V E L K where
  simple : Simple V T.l E
  lists : ∀ F ⊆ E, Small V F → ∃ A : Annuli n K, Fits T V F η A

theorem Ready.sub (p : Ready T V E L K η) (s : H ⊆ E) : Ready T V H L K η :=
  ⟨p.toValid.sub s,fun a _ m _ h => p.simple a _ (s m) _ (s h),
    fun _ g => p.lists _ (g.trans s)⟩

theorem Ready.pick (p : Ready T V E L K η) (t : Fin b ↪o Fin n) :
    Ready (T.pick t) V E L K η := by
  refine ⟨p.toValid.pick t,p.simple,?_⟩
  intro F s h
  obtain ⟨A,g⟩ := p.lists F s h
  refine ⟨⟨A.core,A.lo ∘ t,A.hi ∘ t,A.core_pos,fun i => A.lo_pos (t i),
    fun i => A.valid (t i),fun i => A.near (t i),
    fun _ _ l => A.gaps (t.strictMono l)⟩,g.close,fun _ m i => g.range _ m (t i),
    fun i => g.gap (t i),fun _ m i => g.long _ m (t i)⟩

end
end Voronoi.LocalLists
