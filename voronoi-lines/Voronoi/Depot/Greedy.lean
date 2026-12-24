import Voronoi.Depot.Budget

/-!
# Choosing large observations without paying separately for every covered mark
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
variable {C : ι → ι → Prop} {U : Finset ι}

def Free (J : Finset ι) (C : ι → ι → Prop) := ∀ i ∈ J, ∀ j ∈ J, ¬ C i j

theorem Free.sub (z : Free I C) (s : J ⊆ I) : Free J C :=
  fun _ u _ v => z _ (s u) _ (s v)

/-- Choose a largest remaining observation, then delete all marks
that it covers. The set chosen has no covering relations. -/
theorem greedy [LinearOrder δ] (y : ι → δ)
    (b : ∀ i ∈ I, ∀ j ∈ I, C i j → y i < y j) :
    ∃ J ⊆ I, Free J C ∧ ∀ i ∈ I, i ∉ J → ∃ j ∈ J, C i j := by
  induction I using Finset.strongInductionOn with
  | _ I ih =>
    rcases I.eq_empty_or_nonempty with rfl|n
    · exact ⟨∅,Subset.rfl,by simp [Free],by simp⟩
    obtain ⟨i,u,max₀⟩ := exists_max_image I y n
    let V := I.filter fun j => j ≠ i ∧ ¬ C j i
    have sub : V ⊆ I := filter_subset _ _
    have lt : V ⊂ I := (ssubset_iff_of_subset sub).mpr
      ⟨i,u,fun h => (mem_filter.mp h).2.1 rfl⟩
    obtain ⟨J,t,h,z⟩ := ih V lt (fun _ m _ n => b _ (sub m) _ (sub n))
    have s := insert_subset u (t.trans sub)
    refine ⟨insert i J,s,?_,?_⟩
    · intro a m j v g
      rcases mem_insert.mp m with rfl|d
      · exact (max₀ _ (s v)).not_gt (b _ u _ (s v) g)
      rcases mem_insert.mp v with rfl|w
      · exact (mem_filter.mp (t d)).2.2 g
      exact h _ d _ w g
    intro a m l
    have x := not_or.mp (mt mem_insert.mpr l)
    by_cases q : C a i
    · exact ⟨_,mem_insert_self _ _,q⟩
    obtain ⟨j,e,r⟩ := z _ (mem_filter.mpr ⟨m,x.1,q⟩) x.2
    exact ⟨_,mem_insert_of_mem e,r⟩

theorem cover_choice [LinearOrder δ] (y : ι → δ)
    (b : ∀ i ∈ I, ∀ j ∈ I, C i j → y i < y j) :
    ∃ J ⊆ I, Free J C ∧ ∃ c : ι → ι, ∀ i ∈ I \ J, c i ∈ J ∧ C i (c i) := by
  obtain ⟨J,s,f,u⟩ := greedy y b
  have pick (i : ι) : ∃ j, i ∈ I \ J → j ∈ J ∧ C i j := by
    by_cases m : i ∈ I \ J
    · obtain ⟨j,h⟩ := u i (mem_sdiff.mp m).1 (mem_sdiff.mp m).2
      exact ⟨j,fun _ => h⟩
    exact ⟨i,fun z => (m z).elim⟩
  choose c g using pick
  exact ⟨J,s,f,c,g⟩

/-- A fixed representative pays for one pair and band. -/
theorem transferred (u : ι → ι) (hit : ∀ i ∈ J, u i ∈ U)
    (same : ∀ i ∈ J, e i = e (u i) ∧ f i = f (u i)) :
    units J e f ≤ U.card := by
  have s : J.image (fun i => (e i,f i)) ⊆ U.image (fun i => (e i,f i)) := by
    intro x h
    obtain ⟨i,m,rfl⟩ := mem_image.mp h
    exact mem_image.mpr ⟨_,hit i m,Prod.ext (same i m).1.symm (same i m).2.symm⟩
  exact (card_le_card s).trans card_image_le

/-- At the diameter of the covering mark there are a bounded
number of possible nodes for the short pair. -/
theorem packed (u : ι → ι) (hit : ∀ i ∈ J, u i ∈ U)
    (same : ∀ i ∈ J, e i = e (u i)) (H : ι → Finset γ)
    (size : ∀ i ∈ U, (H i).card ≤ K) (inside : ∀ i ∈ J, p i ∈ H (u i)) :
    units J e p ≤ U.card*K := by
  let L := fun i => (H i).image (fun x => (e i,x))
  have sub : J.image (fun i => (e i,p i)) ⊆ U.biUnion L := by
    intro x h
    obtain ⟨i,m,rfl⟩ := mem_image.mp h
    exact mem_biUnion.mpr ⟨_,hit i m,mem_image.mpr
      ⟨_,inside i m,Prod.ext (same i m).symm rfl⟩⟩
  exact (card_le_card sub).trans
    (Exponent.Storage.union_card_le _ _ fun i m => card_image_le.trans (size i m))

end
end Voronoi.Depot
