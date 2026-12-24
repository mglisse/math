import Voronoi.Compression.Larger

/-!
# Grouping by a finite choice and a set of layers
-/

namespace Voronoi.Compression

open Finset Log Log.Cut Log.Cut.Overlap
open scoped Classical
noncomputable section

variable {α β ι : Type} {k r n b t h H M i j l d m : ℕ}
variable {V : Bool → α → β} {E F S T : Finset α}
variable {P : α → α → Prop} {a : Bool} {e f g x y z : α}
variable {C : ι → α → α → Prop} {U W : Finset ι}
variable {L R : Bool → α → α} {Y : ι → Track α}
variable {N B A : ℕ}

variable {γ : Type} [Fintype γ]

theorem frequent (Q : ι → γ → Prop)
    (ok : ∀ U ⊆ W, k < U.card → ∃ i ∈ U, ∃ t, Q i t)
    (many : Fintype.card γ * n + k < W.card) :
    ∃ U ⊆ W, n < U.card ∧ ∃ t, ∀ i ∈ U, Q i t := by
  let G t := W.filter fun i => Q i t
  by_cases a : ∃ t, n < (G t).card
  · obtain ⟨t,l⟩ := a
    exact ⟨_,filter_subset _ _,l,t,fun i m => (mem_filter.mp m).2⟩
  push Not at a
  have b := Exponent.Storage.union_card_le univ G (B:=n) (fun t _ => a t)
  rw [card_univ] at b
  have y : k < (W \ univ.biUnion G).card := by
    have := le_card_sdiff (t:=W) (s:=univ.biUnion G)
    omega
  obtain ⟨i,m,t,d⟩ := ok _ sdiff_subset y
  exact ((mem_sdiff.mp m).2 (mem_biUnion.mpr
    ⟨t,mem_univ _,mem_filter.mpr ⟨(mem_sdiff.mp m).1,d⟩⟩)).elim

variable [Fintype ι]

theorem group (Q : α → ι → γ → Prop)
    (ok : ∀ e ∈ E, ∀ U ⊆ W, k < U.card → ∃ i ∈ U, ∃ t, Q e i t)
    (many : Fintype.card γ * n + k < W.card)
    (small : ∀ F ⊆ E, ∀ U ⊆ W, n < U.card → ∀ t, (∀ e ∈ F, ∀ i ∈ U, Q e i t) →
      ThinAt V F r) : ThinAt V E (2^Fintype.card ι * Fintype.card γ * r) := by
  let B (y : Finset ι × γ) :=
    E.filter fun e => y.1 ⊆ W ∧ n < y.1.card ∧ ∀ i ∈ y.1, Q e i y.2
  have size : (univ : Finset (Finset ι × γ)).card = 2^Fintype.card ι * Fintype.card γ := by simp
  rw [← size]
  refine Thin.cover B (fun _ _ => filter_subset _ _) ?_ ?_
  · intro e m
    obtain ⟨U,u,p,t,v⟩ := frequent _ (ok e m) many
    exact ⟨(U,t),mem_univ _,mem_filter.mpr ⟨m,u,p,v⟩⟩
  · intro y _
    rcases (B y).eq_empty_or_nonempty with h|⟨e,m⟩
    · simp [Thin,h]
    obtain ⟨_,u,p,_⟩ := mem_filter.mp m
    exact small _ (filter_subset _ _) y.1 u p y.2 (fun _ m => (mem_filter.mp m).2.2.2)

theorem one_color (f : α → ι → γ) (many : Fintype.card γ * n < W.card)
    (small : ∀ F ⊆ E, ∀ U ⊆ W, n < U.card → ∀ t, (∀ e ∈ F, ∀ i ∈ U, f e i = t) →
      ThinAt V F r) : ThinAt V E (2^Fintype.card ι * Fintype.card γ * r) := by
  apply group (k:=0) (n:=n) (fun e i t => f e i = t) _ many small
  intro e _ U _ a
  obtain ⟨i,m⟩ := card_pos.mp a
  exact ⟨i,m,_,rfl⟩

end
end Voronoi.Compression
