import Voronoi.RunLists.Observed

/-!
# Local order is preserved under restrictions and common subsequences
-/

namespace Voronoi.RunLists

open Finset Timeline Tickets Branches CellLists Compression StarTriples Endpoint
open scoped Classical
noncomputable section

variable {α β γ δ ι κ τ ν Z : Type}
variable {I J : Finset ι} {i j : ι} {E W : Finset Z} {z u v : Z}
variable {p q r : ι → γ} {e : ι → α × α} {k : ι → κ} {R R' : ι → ι → Prop}
variable {x y : ι → τ} {w w' : γ → τ} {t : ι → ν}
variable {b n C D K L h m N F : ℕ}
variable {V : Bool → Z → β} {l : Z → α × α} {X : Fin b → Z → ι} {a : Bool}
variable {A : α × α → Finset ν} {P : α → Finset ν}

variable [LinearOrder τ]

theorem Observed.sub (s : Observed I x e R X V l E) (u : W ⊆ E) :
    Observed I x e R X V l W :=
  ⟨s.copies.sub u,fun i _ m => s.mem i _ (u m),fun i _ m => s.label i _ (u m),
    fun i j _ m => s.same i j _ (u m),
    fun a i j lt _ m _ b => s.ord a i j lt _ (u m) _ (u b)⟩

theorem Observed.pick (s : Observed I x e R X V l E) (f : Fin m ↪o Fin b) :
    Observed I x e R (X ∘ f) V l E :=
  ⟨s.copies,fun i => s.mem (f i),fun i => s.label (f i),fun i j => s.same (f i) (f j),
   fun a _ _ lt => s.ord a _ _ (f.strictMono lt)⟩

theorem Observed.weak (s : Observed I x e R X V l E) (u : I ⊆ J)
    (g : ∀ i ∈ I, ∀ j ∈ I, e i = e j → R i j → R' i j) :
    Observed J x e R' X V l E :=
  ⟨s.copies,fun i _ m => u (s.mem i _ m),s.label,fun i j z m =>
    g _ (s.mem i _ m) _ (s.mem j _ m) ((s.label i z m).trans (s.label j z m).symm)
      (s.same i j z m),s.ord⟩

theorem Test.sub (s : Test I x e R h b D) (u : J ⊆ I) :
    Test J x e R h b D :=
  fun sz t => s sz (t.weak u (fun _ _ _ _ _ r => r))

theorem small [Fintype Z] (size : Fintype.card Z ≤ 2^h) : LocalKeys.Size Z h := by
  rw [LocalKeys.Size,Fintype.card_prod,Fintype.card_bool]
  have z := (Towers.height_mono size).trans (Towers.height_exp _)
  have w := (Towers.height_mono (Towers.twice_le_pow (Fintype.card Z))).trans (Towers.height_exp _)
  unfold PlaneCopies.rounds
  omega

end
end Voronoi.RunLists
