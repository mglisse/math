import Voronoi.RunLists.Local

/-!
# Partitioning the occurrences of a pair by their names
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

def named (I : Finset ι) (e : ι → α × α) (k : ι → κ) (t : ι → ν)
    (A : α × α → Finset ν) (a : (α × α) × κ) :=
  (A a.1).filter fun s => ∃ i ∈ I, e i = a.1 ∧ k i = a.2 ∧ t i = s

theorem member {a : (α × α) × κ} {s : ν} (m : s ∈ named I e k t A a) :
    ∃ i ∈ I, e i = a.1 ∧ k i = a.2 ∧ t i = s :=
  (mem_filter.mp m).2

theorem count [Fintype α] (sub : ∀ a, A a ⊆ entries I e t a) (k : ι → κ) :
    mass univ A ≤ ∑ a ∈ I.image (fun i => (e i,k i)), (named I e k t A a).card := by
  rw [mass,← card_sigma,← card_sigma]
  apply card_le_card_of_surjOn
    (fun p : Σ _ : (α × α) × κ, ν => (⟨p.1.1,p.2⟩ : Σ _ : α × α, ν))
  rintro ⟨a,s⟩ m
  have b : s ∈ A a := (mem_sigma.mp m).2
  obtain ⟨i,u,rfl,rfl⟩ := mem_entries.mp (sub _ b)
  exact ⟨⟨(e i,k i),t i⟩,mem_sigma.mpr ⟨mem_image_of_mem _ u,
    mem_filter.mpr ⟨b,i,u,rfl,rfl,rfl⟩⟩,rfl⟩

theorem subset (a : (α × α) × κ) : named I e k t A a ⊆ A a.1 := filter_subset ..

theorem paid [Fintype α] [LinearOrder ν] (c : Charged univ A P)
    (I : Finset ι) (e : ι → α × α) (k : ι → κ) (t : ι → ν) :
    LocalWindows.Paid Prod.fst (named I e k t A) P (I.image fun i => (e i,k i)) := by
  intro a _
  have s : named I e k t A a ⊆ A a.1 := subset _
  exact ⟨(c _ (mem_univ _)).1.sub s,(c _ (mem_univ _)).2.sub s⟩

end
end Voronoi.RunLists
