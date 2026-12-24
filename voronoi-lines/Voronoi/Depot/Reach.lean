import Voronoi.Depot.Route

/-!
# When two recorded ends cover an entire longer path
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

/-- p is the coarse node, t the upper node and q the fine one.
At a strict descent both positions lie below the smaller node. -/
def Stretch (I : Finset ι) (e : ι → α × α) (t p q r : ι → γ) :=
  ∀ ⦃i⦄, i ∈ I → ∀ ⦃j⦄, j ∈ I → e i = e j →
    p i < p j → p j ≤ r i → p i ≤ t j ∧ q i < p j

omit [LinearOrder τ] in
theorem Stretch.sub (g : Stretch I e t p q r) (s : J ⊆ I) :
    Stretch J e t p q r :=
  fun _ m _ n => g (s m) (s n)

theorem nearest (tree : Tree γ F) (low : ∀ i ∈ I, p i ≤ q i) (leaf : ∀ i ∈ I, q i ≤ r i)
    (g : Stretch I e t p q r) : Lanes.Nearest I e p q := by
  refine ⟨low,?_⟩
  intro i m j n h v
  rcases tree.chain v (low j n) with a|a
  · exact a
  exact (a.eq_or_lt).elim Eq.ge
    (fun z => ((g n m h.symm z (v.trans (leaf _ n))).2.not_ge v).elim)

/-- The only requests not served by a direction are at one
of the two stored endpoints. -/
theorem wide (z : Ends I (w ∘ p) e (key I e s p) n D)
    (tree : Tree γ F) (ord : Traversal w)
    (lo : ∀ i ∈ I, t i ≤ p i) (hi : ∀ i ∈ I, p i ≤ q i)
    (listed : ∀ i ∈ I, p i ≤ s i) (below : ∀ i ∈ I, s i ≤ r i)
    (g : Stretch I e t p q r) :
    Supply I e t q (fun i => (e i,p i) ∉ tips z) (2*(n+n)) D := by
  have lane := along tree ord listed e
  apply give _ (fun g => z.out (w g)) (tips_size z) (fun v => z.degree _)
  intro i m
  by_cases a : (e i,p i) ∈ tips z
  · exact ⟨_,a,.inl ⟨lo _ m,hi _ m⟩,fun h => (h a).elim⟩
  have b : p (z.start i) < p i := lt_of_le_of_ne (begins z lane m)
    (fun y => a (by rw [←y]; exact left z m))
  have c : p i < p (z.stop i) := lt_of_le_of_ne (finishes z lane m)
    (fun y => a (by rw [y]; exact right z m))
  have d := g (z.first m).1 m (z.begin_edge m) b
    ((shared listed (z.first m).1 (z.begin_key m)).trans (below _ (z.first m).1))
  have f := g m (z.last m).1 (z.stop_edge m).symm c
    ((shared listed m (z.stop_key m).symm).trans (below _ m))
  have live : Crossing z i :=
    lt_of_le_of_ne (ord.mono (b.trans c).le)
      (fun h => (b.trans c).ne (comparable ord (b.trans c).le h.ge))
  have go := across z ord m live d.1 f.2.le
  exact ⟨_,left z m,.inr go,fun _ => go⟩

omit [PartialOrder γ] in
theorem saved (z : Ends I (w ∘ p) e k n D)
    (h : ∀ i ∈ J, ¬ (e i,p i) ∉ tips z) : units J e p ≤ n+n := by
  have u : J.image (fun i => (e i,p i)) ⊆ tips z := by
    intro x m
    obtain ⟨i,l,rfl⟩ := mem_image.mp m
    exact not_not.mp (h i l)
  exact (card_le_card u).trans (tips_size z)

end
end Voronoi.Depot
