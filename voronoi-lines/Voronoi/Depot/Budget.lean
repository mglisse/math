import Voronoi.Depot.List

/-!
# Uniform costs for lists obtained from a graph test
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
variable {a₀ : Bool → ι → γ} {P : ι → Prop}

/-- A common numerical upper bound for the finitely many tests
used in a proof. The number of graph steps may differ by test. -/
def Allowed (h N b D : ℕ) :=
  2 ≤ b ∧ Tickets.toll b h ≤ N ∧ load b h D ≤ N

def expense (b h D : ℕ) := Tickets.toll b h + load b h D

theorem expense_small (b : ℕ) {d : ℕ → ℕ} (u : Repetition.Small d) :
    Repetition.Small (fun h => expense b h (d h)) :=
  (Tickets.toll_small _).add (load_small _ u)

theorem allowed (q : 2 ≤ b) (p : expense b h D ≤ N) : Allowed h N b D :=
  ⟨q,(Nat.le_add_right _ _).trans p,(Nat.le_add_left _ _).trans p⟩

theorem Allowed.raise (a : Allowed h N b D) (p : N ≤ K) : Allowed h K b D :=
  ⟨a.1,a.2.1.trans p,a.2.2.trans p⟩

theorem Allowed.cells (a : Allowed h N b D) : cells b h ≤ N := by
  have v := a.2.1
  unfold Tickets.toll at v
  omega

variable [Fintype α]

/-- Initial records on a long pair and the repeated-edge test. -/
structure Stock (I : Finset ι) (a : Trio ι α) (w : γ → τ) (p r : ι → γ)
    (s : Bool → ι → γ) (h K N : ℕ) : Prop where
  size : I.card ≤ 2^h
  actual : ∀ c, units I (a.long c) (s c) ≤ K
  listed : ∀ c, ∀ i ∈ I, p i ≤ s c i
  below : ∀ c, ∀ i ∈ I, s c i ≤ r i
  tests : ∃ b D, Allowed h N b D ∧ ∀ c, Repeated I p r (a.long c) w b D

theorem Stock.sub (u : Stock I a w p r a₀ h K N) (s : J ⊆ I) :
    Stock J a w p r a₀ h K N := by
  obtain ⟨b,D,y,t⟩ := u.tests
  exact ⟨(card_le_card s).trans u.size,fun c => (units_sub s _ _).trans (u.actual c),
    fun c _ m => u.listed c _ (s m),fun c _ m => u.below c _ (s m),
    b,D,y,fun c => (t c).sub s⟩

theorem Stock.tables [Fintype γ] (u : Stock I a w p r a₀ h K N)
    (tree : Tree γ F) (ord : Traversal w) : Lists I a w p a₀ (N*(2*K)) N := by
  obtain ⟨b,D,y,t⟩ := u.tests
  intro c
  obtain ⟨f⟩ := lists tree ord u.size y.1 u.actual u.listed u.below t c
  exact f.larger (Nat.mul_le_mul_right _ y.2.1) y.2.2

/-- A graph test on disjoint paths. It is allowed to use a
different mark for the same edge at each step. -/
def PathTest (I : Finset ι) (t q r : ι → γ) (e : ι → α × α)
    (w w' : γ → τ) (h F N : ℕ) :=
  ∃ b D, 2 ≤ b ∧ Lanes.toll b h F ≤ N ∧ load b h D ≤ N ∧
    Lanes.Repeated I t q r e w b D ∧ Lanes.Repeated I t q r e w' b D

theorem PathTest.sub (u : PathTest I t q r e w w' h F N) (s : J ⊆ I) :
    PathTest J t q r e w w' h F N := by
  obtain ⟨b,D,a,l,d,x,y⟩ := u
  exact ⟨b,D,a,l,d,fun E f m => x E f (fun j e => s (m j e)),
    fun E f m => y E f (fun j e => s (m j e))⟩

theorem PathTest.lower (u : PathTest I t q r e w w' h F N)
    (l : ∀ i ∈ I, s i ≤ r i) : PathTest I t q s e w w' h F N := by
  obtain ⟨b,D,a,j,d,x,y⟩ := u
  exact ⟨b,D,a,j,d,fun E f m z k => x E f m z (fun i j a => (k i j a).trans (l _ (m j a))),
    fun E f m z k => y E f m z (fun i j a => (k i j a).trans (l _ (m j a)))⟩

theorem PathTest.get [Fintype γ] [Nonempty γ] (u : PathTest I t q r e w w' h F N)
    (tree : Tree γ F) (ord : Walks w w') (size : I.card ≤ 2^h)
    (lo : ∀ i ∈ I, t i ≤ q i) (hi : ∀ i ∈ I, q i ≤ r i) (price : units I e r ≤ K) :
    Nonempty (File I t q e w w' (2*K*N) N) := by
  obtain ⟨b,D,a,j,d,x,y⟩ := u
  obtain ⟨z⟩ := paths tree ord size a lo hi price x y
  exact ⟨{ z with size := z.size.trans (Nat.mul_le_mul_left _ j)
                  left := fun t x => (z.left t x).trans d
                  right := fun t x => (z.right t x).trans d }⟩

end
end Voronoi.Depot
