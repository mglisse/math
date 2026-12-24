import Voronoi.Condense.Path

/-!
# Counting paths by the first recorded descendant
-/

namespace Voronoi.Condense

open Finset Tickets
open scoped Classical
noncomputable section

variable {ι α γ : Type} [PartialOrder γ]
variable {I : Finset ι} {e : ι → α × α} {p q : ι → γ}
variable {i j : ι} {A B : γ} {H : Finset ((α × α) × γ)}

def table (I : Finset ι) (e : ι → α × α) (p q : ι → γ) :=
  I.image (fun i => (e i,p i)) ∪ I.image (fun i => (e i,q i))

theorem charge (chain : ∀ ⦃a b d : γ⦄, a ≤ d → b ≤ d → a ≤ b ∨ b ≤ a)
    (low : ∀ i ∈ I, p i < q i)
    (single : ∀ ⦃i⦄, i ∈ I → ∀ ⦃j⦄, j ∈ I → e i = e j → p i = p j →
      ∀ A, (e i,A) ∈ table I e p q → p i < A → A ≤ q i → A ≤ q j → i = j) :
    I.card ≤ units I e p + units I e q := by
  let H := table I e p q
  have above (i) (m : i ∈ I) : (e i,p i) ∈ H :=
    mem_union_left _ (mem_image_of_mem (fun j => (e j,p j)) m)
  have below (i) (m : i ∈ I) : (e i,q i) ∈ H :=
    mem_union_right _ (mem_image_of_mem (fun j => (e j,q j)) m)
  rcases I.eq_empty_or_nonempty with z|n
  · rw [z,card_empty]; exact Nat.zero_le _
  letI : Nonempty γ := ⟨p n.choose⟩
  choose! A a using fun i m => first (below i m) (low i m)
  have inj : Set.InjOn (fun i => (e i,A i)) ↑I := by
    intro i mi j mj h
    obtain ⟨x,y⟩ := Prod.mk.inj h
    have d := a i mi
    have g := a j mj
    rw [←y] at g
    have b : p i = p j := (chain d.top.le g.top.le).elim
      (fun r => d.same g x r (above _ mj)) (fun r => (g.same d x.symm r (above _ mi)).symm)
    exact single mi mj x b _ d.mem d.top d.bot g.bot
  rw [←card_image_of_injOn inj]
  refine (card_le_card (show I.image (fun i => (e i,A i)) ⊆ H from
    image_subset_iff.mpr (fun i m => (a i m).mem))).trans ?_
  exact card_union_le .. 

end
end Voronoi.Condense
