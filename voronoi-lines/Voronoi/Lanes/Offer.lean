import Voronoi.Lanes.File

/-!
# Reading a direction at every node of the actual branch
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

variable [LinearOrder τ] {A B : Finset ((α × α) × γ)} {out out' : τ → α → Finset α}
variable [PartialOrder γ] {a : File I p q e w w' n D}

def File.both (a : File I p q e w w' n D) (v : γ) (x : α) :=
  a.out (w v) x ∪ a.other (w' v) x

theorem File.bound (a : File I p q e w w' n D) (v : γ) (x : α) :
    (a.both v x).card ≤ D+D :=
  (card_union_le _ _).trans (Nat.add_le_add (a.left _ _) (a.right _ _))

theorem File.last (a : File I p q e w w' n D)
    (low : ∀ i ∈ I, p i ≤ q i) (m : i ∈ I) : a.cell i ≤ q i :=
  (a.law m).elim And.right fun h => h.1.trans (low i m)

theorem File.higher (a : File I p q e w w' n D)
    (m : i ∈ I) (z : ¬ p i ≤ a.cell i) : a.cell i ≤ p i :=
  ((a.law m).resolve_left (fun h => z h.1)).1

theorem File.high (a : File I p q e w w' n D)
    (ord : Walks w w') (m : i ∈ I) (z : ¬ p i ≤ a.cell i) :
    Send a.both (a.cell i) (p i) (q i) (e i) := by
  obtain ⟨le,u⟩ := (a.law m).resolve_left (fun h => z h.1)
  rcases u with ⟨_,d,r⟩|⟨_,d,r⟩
  · exact ⟨le,d,fun v l k =>
      mem_union_left _ (r _ (ord.left.mono l) (ord.left.mono k))⟩
  exact ⟨le,d,fun v l k =>
    mem_union_right _ (r _ (ord.right.mono l) (ord.right.mono k))⟩

/-- All higher starts can be used in the deletion argument. -/
theorem File.offer (a : File I p q e w w' n D) (ord : Walks w w')
    (low : ∀ i ∈ I, p i ≤ q i) :
    Supply I e p q (fun i => ¬ p i ≤ a.cell i) (2*n) (D+D) := by
  apply give _ a.both a.size a.bound
  intro i m
  refine ⟨a.cell i,mem_image_of_mem (fun i => (e i,a.cell i)) m,?_,a.high ord m⟩
  by_cases z : p i ≤ a.cell i
  · exact .inl ⟨z,a.last low m⟩
  exact .inr (a.high ord m z)

/-- The first traversal may give a direction on a longer segment
than just the branch. This is used at the fine cell. -/
theorem File.traversal (a : File I p q e w w' n D)
    (ord : Walks w w') (low : ∀ i ∈ I, p i ≤ q i) (m : i ∈ I)
    (z : ¬ p i ≤ a.cell i) :
    Send a.out (w (a.cell i)) (w (a.cell i)) (w (p i)) (e i) ∨
    Send a.other (w' (a.cell i)) (w' (a.cell i)) (w' (p i)) (e i) := by
  obtain ⟨_,u⟩ := (a.law m).resolve_left (fun h => z h.1)
  rcases u with ⟨_,d,r⟩|⟨_,d,r⟩
  · exact .inl ⟨le_rfl,d,fun _ l k => r _ l (k.trans (ord.left.mono (low _ m)))⟩
  exact .inr ⟨le_rfl,d,fun _ l k => r _ l (k.trans (ord.right.mono (low _ m)))⟩

end
end Voronoi.Lanes
