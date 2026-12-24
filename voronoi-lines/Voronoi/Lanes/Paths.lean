import Voronoi.Lanes.Join

/-!
# The path statement with the two repeated-edge hypotheses separated
-/

namespace Voronoi.Lanes

open Finset Timeline Tickets Branches
open scoped Classical
noncomputable section

variable {α β γ δ ι κ τ ν : Type}
variable {I J : Finset ι} {i j u v : ι}
variable {p q : ι → γ} {e : ι → α × α} {k : ι → κ}
variable {x y : ι → τ} {w w' : γ → τ}
variable {b n D K L h m F : ℕ}

variable [PartialOrder γ] [LinearOrder τ] {r d : ι → γ}

variable [Fintype γ] [Nonempty γ] [Fintype α]

/-- On each tested edge, every request contains every record in
the same run. Only the order between different edges uses w. -/
def Repeated (I : Finset ι) (p q r : ι → γ) (e : ι → α × α)
    (w : γ → τ) (b D : ℕ) :=
  ∀ (E : Finset (α × α)) (f : Fin b → E → ι),
    (∀ j a, f j a ∈ I) → (∀ j (a : E), e (f j a) = a.val) →
    (∀ j j' a, q (f j a) ≤ r (f j' a)) →
    (∀ j j', j < j' → ∀ a a', w (q (f j a)) < w (q (f j' a'))) →
    (∀ j j', j < j' → ∀ a, q (f j a) < p (f j' a)) → Cheap E D

omit [Fintype γ] [Nonempty γ] in
theorem test (tree : Tree γ F) (ord : Traversal w)
    (low : ∀ i ∈ I, p i ≤ q i) (sub : ∀ i ∈ I, q i ≤ r i)
    (u : Repeated I p q r e w b D) :
    Test I (w ∘ p) (w ∘ q) e (key I e r q) b D := by
  intro E f m a k z d
  have reach (i j) (v : E) := shared sub (m j v) (k j i v)
  apply u E f m a reach z
  intro i j o v
  have t := (low _ (m j v)).trans (sub _ (m j v))
  have g : ¬ p (f j v) ≤ q (f i v) := fun h => (d i j o v).not_ge (ord.mono h)
  exact lt_of_le_not_ge ((tree.chain (reach i j v) t).resolve_right g) g

/-- A named short path in either preorder, with a record at or
below its bottom. -/
theorem paths (tree : Tree γ F) (ord : Walks w w') (size : I.card ≤ 2^h) (big : 2 ≤ b)
    (low : ∀ i ∈ I, p i ≤ q i) (sub : ∀ i ∈ I, q i ≤ r i)
    (price : units I e r ≤ K) (l : Repeated I p q r e w b D)
    (v : Repeated I p q r e w' b D) :
    Nonempty (File I p q e w w' (2*K * toll b h F) (load b h D)) :=
  file tree ord size big low ((cheap tree sub e).trans (Nat.mul_le_mul_left 2 price))
    (runs tree ord.left sub e) (runs tree ord.right sub e)
    (test tree ord.left low sub l) (test tree ord.right low sub v)

omit [Fintype γ] [Nonempty γ] in
/-- The version needed when requesting a particular node. -/
theorem at_node (sub : ∀ i ∈ I, q i ≤ r i)
    (u : ∀ (E : Finset (α × α)) (f : Fin b → E → ι),
      (∀ j a, f j a ∈ I) → (∀ j (a : E), e (f j a) = a.val) →
      (∀ j j' a, q (f j a) ≤ r (f j' a)) →
      (∀ j j', j < j' → ∀ a a', w (q (f j a)) < w (q (f j' a'))) → Cheap E D) :
    Recurs I (w ∘ q) e (key I e r q) b D :=
  fun E f m a k z => u E f m a (fun i j v => shared sub (m j v) (k j i v)) z

end
end Voronoi.Lanes
