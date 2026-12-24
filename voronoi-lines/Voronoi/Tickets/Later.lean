import Voronoi.Tickets.Give
import Voronoi.Branches.Tree

/-!
# Using the last served time to look up all earlier requests in a subtree
-/

namespace Voronoi.Tickets

open Finset Timeline Repetition Runs
open scoped Classical
noncomputable section

variable {α β γ δ ι κ τ ν : Type}
variable {I J : Finset ι} {i j u v : ι}
variable {p : ι → τ} {e : ι → α × α} {k : ι → κ}
variable {f : ι → β} {g : ι → γ} {w : ι → δ}
variable {b n D K L h m : ℕ}

variable [LinearOrder τ] {a : Ends I p e k n D} {q : ι → τ}
variable {r : Option Bool}

/-- For each nonfinal demand we keep a direction. The final demands
of one interval can all use a single stored time. -/
def Ends.early (a : Ends I p e k n D) (i : ι) := p i < p (a.stop i)

theorem Ends.stop_edge (a : Ends I p e k n D) (m : i ∈ I) :
    e (a.stop i) = e i := a.label (a.last m).1 m (a.right m)

theorem Ends.stop_key (a : Ends I p e k n D) (m : i ∈ I) :
    k (a.stop i) = k i := a.name (a.last m).1 m (a.right m)

theorem Ends.begin_edge (a : Ends I p e k n D) (m : i ∈ I) :
    e (a.start i) = e i := a.label (a.first m).1 m (a.left m)

theorem Ends.begin_key (a : Ends I p e k n D) (m : i ∈ I) :
    k (a.start i) = k i := a.name (a.first m).1 m (a.left m)

theorem Ends.final_time (a : Ends I p e k n D) (m : i ∈ I) (z : ¬ a.early i) :
    p (a.stop i) = p i := le_antisymm (not_lt.mp z) (a.last m).2

theorem Ends.colors (a : Ends I p e k n D) (s : J ⊆ I) (z : ∀ i ∈ J, ¬ a.early i)
    (fix : ∀ ⦃i⦄, i ∈ I → ∀ ⦃j⦄, j ∈ I →
      e i = e j → k i = k j → p i = p j → f i = f j) :
    units J e f ≤ n := by
  have law : Knows J a.start (fun i => (e i,f i)) := by
    intro i u j v eq
    have d := a.label (s u) (s v) eq
    exact Prod.ext d (fix (s u) (s v) d (a.name (s u) (s v) eq)
      ((a.final_time (s u) (z _ u)).symm.trans
        ((congrArg p (a.finish (s u) (s v) eq)).trans (a.final_time (s v) (z _ v)))))
  exact law.card.trans ((card_le_card (image_mono _ s)).trans a.size)

/-- The extra times after each request can all be covered as long
as they are earlier than the end of the interval. -/
theorem Ends.extend (a : Ends I p e k n D) (lo : ∀ i ∈ I, p i ≤ q i)
    (up : ∀ i ∈ I, a.early i → q i ≤ p (a.stop i)) :
    Supply I e p q a.early (2*(n+n)) D := by
  let L := (I.image a.start).image fun i => (e i,p i)
  let H := (I.image a.stop).image fun i => (e i,p i)
  have size : (L ∪ H).card ≤ n+n := (card_union_le _ _).trans
    (Nat.add_le_add (card_image_le.trans a.size) (card_image_le.trans a.stop_size))
  apply give _ a.out size a.degree
  intro i m
  by_cases z : a.early i
  · have send : Send a.out (p (a.start i)) (p i) (q i) (e i) :=
      ⟨(a.first m).2,a.dir i,fun u l r => a.live m ((a.first m).2.trans_lt z)
        u l (r.trans (up i m z))⟩
    exact ⟨_,mem_union_left _ (mem_image.mpr
      ⟨_,mem_image_of_mem a.start m,Prod.ext (a.begin_edge m) rfl⟩),
        .inr send,fun _ => send⟩
  exact ⟨p i,mem_union_right _ (mem_image.mpr
    ⟨_,mem_image_of_mem a.stop m,Prod.ext (a.stop_edge m) (a.final_time m z)⟩),
    .inl ⟨le_rfl,lo i m⟩,fun v => (z v).elim⟩

open Branches

variable [PartialOrder γ] {v₀ w₀ : ι → γ} {rank : γ → τ}

/-- On one name, different cells of a long pair are incomparable.
Thus each earlier served cell has its whole subtree available, with
no bound on the depth or number of other requests inside it. -/
theorem subtree (a : Ends I (rank ∘ v₀) e k n D) (ord : Traversal rank)
    (low : ∀ i ∈ I, v₀ i ≤ w₀ i)
    (sep : ∀ ⦃i⦄, i ∈ I → ∀ ⦃j⦄, j ∈ I →
      e i = e j → k i = k j → v₀ i ≤ v₀ j → v₀ i = v₀ j) :
    Supply I e (rank ∘ v₀) (rank ∘ w₀) a.early (2*(n+n)) D := by
  apply a.extend (fun i m => ord.mono (low i m))
  intro i m z
  change rank (v₀ i) < rank (v₀ (a.stop i)) at z
  by_contra! h
  have b := ord.between (low i m) z.le (le_of_lt h)
  exact z.ne (congrArg rank (sep m (a.last m).1
    (a.stop_edge m).symm (a.stop_key m).symm b))

end
end Voronoi.Tickets
