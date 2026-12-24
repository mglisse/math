import Voronoi.Germ.Reindex
import Voronoi.Germ.Billing
import Voronoi.Exponent.Roles

/-!
# Reducing to colored weak quartets with one occurrence per pair at each point
-/

namespace Voronoi.Germ

open Finset Exponent Exponent.Nearest Arbitrary Set Filter
open scoped Classical Topology ContDiff
noncomputable section

variable {α : Type} {L B : α → Site R3} {S T U V : Finset α}
variable {i j k l : α} {x y z p v w e : R3} {t r s : ℝ} {a b d m n G : ℕ}

def limit := Nat.find few

theorem limit_good : Few limit := (Nat.find_spec few).2

theorem limit_pos : 1 ≤ limit := (Nat.find_spec few).1

/-- All information required of the records for the geometric tests.
Even if many quartets are based at the same point, a specified pair
appears there at most once. -/
structure Tested (L : α → Site R3) [Fintype α] (M : Finset (Finset α))
    (X : Finset α → R3) (c : α → Fin 4) : Prop where
  size : ∀ W ∈ M, W.card = 4
  colors : ∀ W ∈ M, Set.InjOn c (W : Set α)
  weak : ∀ W ∈ M, Weak L W (X W)
  sep : ∀ W ∈ M, Separate L W (X W)
  once : ∀ U ∈ M, ∀ W ∈ M, X U = X W → ∀ i ∈ U, ∀ j ∈ U, i ≠ j → i ∈ W → j ∈ W → U = W
  tests : ∀ S : Finset α, ∃ E : Finset R3, E.card ≤ cost limit S.card ∧
    ∀ W ∈ M, X W ∉ E → ∀ i ∈ W, ∀ j ∈ W, i ≠ j → i ∈ S → j ∈ S →
      (∀ l ∈ S, c l = c i ∨ c l = c j) → Exposed L (S ∩ winners L (X W)) (X W) i j

def TestCost (n G : ℕ) :=
  ∀ {α : Type} [Fintype α] [LinearOrder α], 1 ≤ Fintype.card α → Fintype.card α ≤ n →
    ∀ L : α → Site R3, Distinct L → ∀ M X c, Tested L M X c → M.card ≤ G*(Fintype.card α)^2

/-- For a fixed input only its own subfamilies need the bound.
Use the isolation that accompanies every record. -/
def Records (L : α → Site R3) (G : ℕ) :=
  ∀ {β : Type} [Fintype β] [LinearOrder β] (e : β ↪ α), 1 ≤ Fintype.card β →
    Distinct (L ∘ e) → ∀ M X c, Tested (L ∘ e) M X c →
      (∀ W ∈ M, Isolated (ties (L ∘ e) W) (X W)) → M.card ≤ G*(Fintype.card β)^2

theorem TestCost.records [Fintype α] (t : TestCost (Fintype.card α) G) (L : α → Site R3) :
    Records L G :=
  fun {_} [_] [_] e p d M X c h _ =>
    t p (Fintype.card_le_of_injective e e.injective) _ d M X c h

variable [Fintype α] {A : Finset R3} {F : R3 → Finset (Finset α)}
variable {M : Finset (Finset V)} {X : Finset V → R3} {c : V → Fin 4}

theorem tested [Nonempty α] (l : Distinct L) (h : ∀ x ∈ A, ListAt L V x (F x))
    (use : ∀ U ∈ M, X U ∈ A ∧ whole U ∈ F (X U))
    (col : ∀ U ∈ M, Set.InjOn c (U : Set V)) : Tested (sample L V) M X c := by
  have g (U) (m : U ∈ M) := (h _ (use U m).1).data _ (use U m).2
  refine ⟨fun U m => (whole_card U).symm.trans (g _ m).basic.2.1,col,?_,?_,?_,?_⟩
  · intro U m i a
    exact (exact_winners _ _).win (win_sub (g _ m) a)
  · intro U m i a j b ne
    exact (g _ m).basic.2.2.2.1 _ (whole_mem.mpr a) _ (whole_mem.mpr b)
      (fun z => ne (Subtype.ext z))
  · intro U u W w e i a j b ne p q
    exact whole_inj ((h _ (use U u).1).sparse _ (use U u).2 _ (by rw [e]; exact (use W w).2)
      _ (whole_mem.mpr a) _ (whole_mem.mpr b) (fun f => ne (Subtype.ext f))
      (whole_mem.mpr p) (whole_mem.mpr q))
  · intro S
    obtain ⟨E,k,f⟩ := faults l limit_good (whole S)
    rw [whole_card] at k
    refine ⟨E,k,?_⟩
    intro W m out i u j v d a b t
    convert test_up (g W m) (fun e => out (f _ e)) a b d u v fun k mk p =>
      (t k mk).imp (col _ m p u) (col _ m p v) using 1
    congr 2
    exact Subsingleton.elim _ _

omit [Fintype α] in
theorem four_colors {β : Type} [Fintype β] {B : Finset (Finset β)}
    (h : ∀ U ∈ B, U.card = 4) :
    ∃ C ⊆ B, B.card ≤ 256*C.card ∧ ∃ c : β → Fin 4, ∀ U ∈ C, Set.InjOn c (U : Set β) := by
  have role (S : Finset β) : ∃ f : β → Fin 4, S ∈ B → Set.InjOn f (S : Set β) := by
    by_cases hs : S ∈ B
    · let g := Fintype.equivFinOfCardEq (show Fintype.card S = 4 by simpa using h _ hs)
      refine ⟨fun x => if hx : x ∈ S then g ⟨x,hx⟩ else 0,?_⟩
      intro _ x hx y hy eq
      simp only [dif_pos (show x ∈ S from hx),dif_pos (show y ∈ S from hy)] at eq
      exact congrArg Subtype.val (g.injective eq)
    · exact ⟨fun _ => 0,fun m => (hs m).elim⟩
  choose r u using role
  obtain ⟨c,m⟩ := Count.Color.retain B h r
  rw [Fintype.card_fin] at m
  refine ⟨_,filter_subset _ _,m,c,?_⟩
  intro U n i a j b e
  obtain ⟨p,q⟩ := mem_filter.mp n
  exact u _ p a b ((q _ a).symm.trans (e.trans (q _ b)))

end
end Voronoi.Germ
