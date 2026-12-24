import Voronoi.Depot.Reach

/-!
# The first two different times pay for the colors of all noncrossing requests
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

/-- A request with a different color at some served time strictly
between the initial one and its own. Repetitions of a color are free. -/
def Third (z : Ends I (w ∘ p) e k n D) (f : ι → β) (i : ι) :=
  ∃ j ∈ I, z.start j = z.start i ∧
    w (p (z.start i)) < w (p j) ∧ w (p j) < w (p i) ∧ f i ≠ f j

omit [PartialOrder γ] in
theorem tie (z : Ends I (w ∘ p) e k n D) (m : i ∈ I) (y : j ∈ I)
    (hi : ¬ Third z f i) (hj : ¬ Third z f j) (same : z.start i = z.start j) (ne : f i ≠ f j)
    (a : (w (p (z.start i)) < w (p i)) ↔ (w (p (z.start j)) < w (p j))) :
    w (p i) = w (p j) := by
  by_cases q : w (p (z.start i)) < w (p i)
  · rcases lt_trichotomy (w (p i)) (w (p j)) with u|u|u
    · exact (hj ⟨i,m,same,by rwa [←same],u,Ne.symm ne⟩).elim
    · exact u
    exact (hi ⟨j,y,same.symm,by rw [same]; exact a.mp q,u,ne⟩).elim
  have b := le_antisymm (not_lt.mp q) (z.first m).2
  have c := le_antisymm (not_lt.mp (mt a.mpr q)) (z.first y).2
  rw [b,c,same]

theorem two (z : Ends I (w ∘ p) e k n D) (ord : Traversal w) (lane : Along I p e k w)
    (sub : J ⊆ I) (h : ∀ i ∈ J, ¬ Third z f i)
    (single : ∀ ⦃i⦄, i ∈ I → ∀ ⦃j⦄, j ∈ I → e i = e j → p i = p j → f i = f j) :
    units J e f ≤ n*2 := by
  let flag := fun i => decide (w (p (z.start i)) < w (p i))
  have b : Knows J (fun i => (z.start i,flag i)) (fun i => (e i,f i)) := by
    intro i u j v a
    obtain ⟨eq,x⟩ := Prod.mk.inj a
    have same := z.label (sub u) (sub v) eq
    have d := z.name (sub u) (sub v) eq
    refine Prod.ext same ?_
    by_contra ne
    have y := tie z (sub u) (sub v) (h _ u) (h _ v) eq ne (by simpa [flag] using x)
    exact ne (single (sub u) (sub v) same
      (comparable ord (lane (sub u) (sub v) same d y.le) y.ge))
  have bound : J.image (fun i => (z.start i,flag i)) ⊆ I.image z.start ×ˢ univ := by
    intro x m
    obtain ⟨i,u,rfl⟩ := mem_image.mp m
    exact mem_product.mpr ⟨mem_image_of_mem z.start (sub u),mem_univ _⟩
  refine (store b).trans ((card_le_card bound).trans ?_)
  rw [card_product]
  exact Nat.mul_le_mul_right _ z.size

/-- An earlier request is at or above the required cell if there
is an intermediate observation with a different color. -/
def Reaches (I : Finset ι) (e : ι → α × α) (p r t : ι → γ) (f : ι → β) :=
  ∀ ⦃i⦄, i ∈ I → ∀ ⦃j⦄, j ∈ I → ∀ ⦃u⦄, u ∈ I →
    e i = e j → e j = e u → p i < p j → p j < p u →
    p j ≤ r i → p u ≤ r j → f u ≠ f j → p i ≤ t u

theorem reach (z : Ends I (w ∘ p) e (key I e s p) n D)
    (tree : Tree γ F) (ord : Traversal w) (listed : ∀ i ∈ I, p i ≤ s i)
    (below : ∀ i ∈ I, s i ≤ r i) (g : Reaches I e p r t f)
    (m : i ∈ I) (h : Third z f i) : p (z.start i) ≤ t i ∧ Crossing z i := by
  obtain ⟨j,u,a,l,d,ne⟩ := h
  have v := z.label u m a
  have b := z.name u m a
  have y := (z.begin_edge m).trans v.symm
  have x := (z.begin_key m).trans b.symm
  have lane := along tree ord listed e
  have lt {i j} (mi : i ∈ I) (mj : j ∈ I) (q : e i = e j)
      (k : key I e s p i = key I e s p j) (e₀ : w (p i) < w (p j)) : p i < p j :=
    lt_of_le_of_ne (lane mi mj q k e₀.le) (fun z => e₀.ne (congrArg w z))
  exact ⟨g (z.first m).1 u m y v (lt (z.first m).1 u y x l) (lt u m v b d)
    ((shared listed (z.first m).1 x).trans (below _ (z.first m).1))
    ((shared listed u b).trans (below _ u)) ne, (l.trans d).trans_le (z.last m).2⟩

end
end Voronoi.Depot
