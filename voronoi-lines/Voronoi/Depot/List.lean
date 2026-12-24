import Voronoi.Depot.Covered

/-!
# From descendant records to an interval on one branch of a long pair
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

variable [Fintype α]

/-- Every observation of an edge lies below every tested node on that edge. -/
def Repeated (I : Finset ι) (p r : ι → γ) (e : ι → α × α)
    (w : γ → τ) (b D : ℕ) :=
  ∀ (E : Finset (α × α)) (f : Fin b → E → ι),
    (∀ j a, f j a ∈ I) → (∀ j (a : E), e (f j a) = a.val) →
    (∀ j j' a, p (f j a) ≤ r (f j' a)) →
    (∀ j j', j < j' → ∀ a a', w (p (f j a)) < w (p (f j' a'))) → Cheap E D

theorem Repeated.sub (u : Repeated I p r e w b D) (s : J ⊆ I) :
    Repeated J p r e w b D := fun E f h => u E f fun j a => s (h j a)

theorem Repeated.relax (u : Repeated I p r e w b D) (below : ∀ i ∈ I, s i ≤ r i) :
    Repeated I p s e w b D := fun E f h eq g => u E f h eq
      (fun i j a => (g i j a).trans (below _ (h j a)))

variable [Fintype γ]

theorem lists (tree : Tree γ F) (ord : Traversal w)
    (size : I.card ≤ 2^h) (big : 2 ≤ b)
    (actual : ∀ c, units I (a.long c) (a₀ c) ≤ K)
    (listed : ∀ c, ∀ i ∈ I, p i ≤ a₀ c i)
    (below : ∀ c, ∀ i ∈ I, a₀ c i ≤ r i)
    (test : ∀ c, Repeated I p r (a.long c) w b D) :
    Lists I a w p a₀ (Tickets.toll b h * (2*K)) (load b h D) := by
  intro c
  have t := (test c).relax (below c)
  obtain ⟨z⟩ := ends size big (runs tree ord (listed c) (a.long c)) (at_node (listed c) t)
  exact z.larger (Nat.mul_le_mul_left _
    ((cheap tree (listed c) _).trans (Nat.mul_le_mul_left _ (actual c)))) le_rfl

omit [Fintype γ] [Fintype α] in
theorem coarse (tree : Tree γ F) (ord : Traversal w)
    (valid : a.Valid I) (l : Lists I a w p a₀ n D)
    (listed : ∀ c, ∀ i ∈ I, p i ≤ a₀ c i)
    (below : ∀ c, ∀ i ∈ I, a₀ c i ≤ r i)
    (lo : ∀ i ∈ I, t i ≤ p i) (hi : ∀ i ∈ I, p i ≤ q i)
    (g : ∀ c, Stretch I (a.long c) t p q r)
    (short : Supply I a.short t q P K L) :
    ∃ J ⊆ I, I.card ≤ (K + 2*(n+n) + 2*(n+n))*(3*(L+D+D)) + J.card ∧
      (∀ i ∈ J, ¬ P i) ∧ (∀ c, units J (a.long c) p ≤ n+n) := by
  let z := fun c => Classical.choice (l c)
  have f (c) := wide (z c) tree ord lo hi (listed c) (below c) (g c)
  obtain ⟨J,s,y,k⟩ := thin valid (fun _ _ => fun _ _ h t => tree.chain h t)
    (fun i m => (lo _ m).trans (hi _ m)) short (f false) (f true)
  refine ⟨J,s,y,fun _ m => (k _ m).1,?_⟩
  rintro (_|_)
  · exact saved (z false) fun _ m => (k _ m).2.1
  exact saved (z true) fun _ m => (k _ m).2.2

end
end Voronoi.Depot
