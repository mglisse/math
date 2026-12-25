import Voronoi.TreeBudget.Price
import Voronoi.SpatialTree.Walks

/-!
# A separate spatial node for every pair on a path
-/

namespace Voronoi.PathGrid

open Finset Exponent Exponent.Count SpatialTree Exponent.Spatial Branches
open scoped Classical
noncomputable section

variable {E α ι κ β : Type} [MetricSpace E] {S : Finset E} {f : Levels S}
variable [Fintype α] [LinearOrder α] [Fintype ι]
variable {p q : ι → Node f} {g : ι → Finset α} {w : Node f → ℕ}
variable {F : α × α → Node f → Prop} {z : ι → Finset α → β}
variable {C D G K L M n m h k b t : ℕ} {R : ℝ}

def Covers (g : ι → Finset α) (p q : ι → Node f) (F : α × α → Node f → Prop) :=
  ∀ i e, e ∈ two (g i) → ∃ u, p i ≤ u ∧ u ≤ q i ∧ F e u

def Test (F : α × α → Node f → Prop) (h L b C : ℕ) (R : ℝ) :=
  ∀ (κ : Type) [Fintype κ] [LinearOrder κ] [Nonempty κ] (u : κ → Node f)
    (A : α × α → Finset κ), Fintype.card κ ≤ 2^h → (∀ e, ∀ i ∈ A e, F e (u i)) →
      LocalRings.Geometric (fun _ i => u i) A L b C R

/-- Truncate each path at a chosen node for the pair. For a fixed pair,
the truncated paths of distinct observations must be disjoint. -/
structure Located (v : κ → Node f) (A : α × α → Finset κ) (t : α × α → κ → Node f)
    (F : α × α → Node f → Node f → Prop) : Prop where
  data : ∀ e, ∀ i ∈ A e, F e (t e i) (v i)
  low : ∀ e, ∀ i ∈ A e, t e i ≤ v i
  apart : ∀ e, ∀ i ∈ A e, ∀ j ∈ A e, ∀ c, t e i ≤ c → c ≤ v i →
    t e j ≤ c → c ≤ v j → i = j

def Across (g : ι → Finset α) (p q : ι → Node f)
    (F : α × α → Node f → Node f → Prop) :=
  ∀ i e, e ∈ two (g i) → ∃ u, p i ≤ u ∧ u ≤ q i ∧ F e (p i) u

def PathTest (F : α × α → Node f → Node f → Prop) (h L b C : ℕ) (R : ℝ) :=
  ∀ (κ : Type) [Fintype κ] [LinearOrder κ] [Nonempty κ] (u : κ → Node f)
    (A : α × α → Finset κ) (a : α × α → κ → Node f),
      Fintype.card κ ≤ 2^h → Located u A a F →
        LocalRings.Geometric (fun _ i => u i) A L b C R

def rank (h : ℕ) := 3*h+1

omit [Fintype ι] [LinearOrder α] [Fintype α] in
theorem injective (o : Traversal w) : Function.Injective w := by
  intro a b r
  exact le_antisymm (o.between le_rfl r.le r.ge) (o.between le_rfl r.ge r.le)

omit [LinearOrder α] in
theorem number (size : Fintype.card α ≤ 2^h) (card : Fintype.card ι ≤ 2^h) :
    Fintype.card ι + Fintype.card ((α × α) × ι) ≤ 2^rank h := by
  rw [Fintype.card_prod,Fintype.card_prod]
  have v := Nat.mul_le_mul (Nat.mul_le_mul size size) card
  rw [← pow_add,← pow_add,show h+h+h = 3*h by omega] at v
  have t := card.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (show h ≤ 3*h by omega))
  unfold rank
  rw [pow_succ]
  omega

end
end Voronoi.PathGrid
