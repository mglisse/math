import Voronoi.Endpoint.Product

/-!
# The split nodes of the product trees, ordered by inclusion
-/

namespace Voronoi.Endpoint

open Finset Timeline Rounding Log Exponent.Spatial Orders.Space
open scoped Classical
noncomputable section

variable {α ι : Type} [LinearOrder ι]
variable {A B : α × α → Finset ι} {φ : α → ι → ι} {P : α → Finset ι}
variable {E : Type} [MetricSpace E] {S : Finset E} {p : α → ι → E}
variable {k n C D t s r u L : ℕ} {K : ℝ} {x y : α} {i j l : ι}
variable {g : Grid p} {a : Bool} {e : α × α}

/-- Use the least chosen occurrence in a product cell as its name.
The division must be at this very level. -/
@[ext]
structure Fork (g : Grid p) (A : α × α → Finset ι) where
  edge : α × α
  level : ℕ
  key : ι
  chosen : key ∈ A edge
  least : ∀ i ∈ A edge, g.duo edge level i = g.duo edge level key → key ≤ i
  pos : 0 < level
  divides : ∃ j ∈ A edge, g.joint edge key j = level

namespace Fork

variable {v w z : Fork g A}

theorem mem_levels [Fintype α] [Fintype ι] (v : Fork g A) : v.level ∈ g.levels := by
  obtain ⟨j,_,h⟩ := v.divides
  exact h ▸ g.joint_mem _ _ _

instance [Fintype α] [Fintype ι] : Fintype (Fork g A) :=
  Fintype.ofInjective
    (fun v : Fork g A => (v.edge,(⟨v.level,v.mem_levels⟩ : g.levels),v.key))
    (fun _ _ h => Fork.ext (congrArg Prod.fst h)
      (congrArg (fun u => u.2.1.val) h) (congrArg (fun u => u.2.2) h))

def place (t : ℕ) (v : Fork g A) :=
  (v.edge,g.duo v.edge t v.key)

theorem higher (l : s ≤ t) (h : place s v = place s w) :
    place t v = place t w := by
  simp only [place,Prod.mk.injEq] at h ⊢
  obtain ⟨e,z⟩ := h
  rw [e] at z ⊢
  exact ⟨rfl,g.above l z⟩

theorem minimal (h : place v.level v = place v.level w) : v.key ≤ w.key := by
  obtain ⟨e,b⟩ := Prod.mk.inj h
  exact v.least w.key (e.symm ▸ w.chosen) (by rw [e] at *; exact b.symm)

instance : PartialOrder (Fork g A) where
  le v w := v.level ≤ w.level ∧ place w.level v = place w.level w
  le_refl _ := ⟨le_rfl,rfl⟩
  le_trans _ _ _ h k := ⟨h.1.trans k.1,(higher k.1 h.2).trans k.2⟩
  le_antisymm v w h k := by
    have e := le_antisymm h.1 k.1
    exact Fork.ext (congrArg Prod.fst h.2) e
      (le_antisymm (minimal k.2.symm) (minimal h.2.symm))

theorem below : v ≤ w ↔ v.level ≤ w.level ∧ place w.level v = place w.level w := Iff.rfl

theorem ascend (x : z ≤ v) (y : z ≤ w) (l : w.level ≤ v.level) : w ≤ v :=
  ⟨l,(higher l y.2.symm).trans x.2⟩

instance : IsWood (Fork g A) where
  compare := fun a b => (le_total _ _).imp (ascend b a) (ascend a b)

theorem same_edge (h : v ≤ w) : v.edge = w.edge := congrArg Prod.fst h.2

theorem same_cell (h : v ≤ w) : g.duo w.edge w.level v.key = g.duo w.edge w.level w.key := by
  have b := h.2
  rw [place,place,same_edge h] at b
  exact (Prod.mk.inj b).2

theorem strict (h : v < w) : v.level < w.level :=
  lt_of_not_ge (fun r => h.not_ge (ascend le_rfl h.le r))

theorem up (h : v ≤ w) (a : Bool) :
    g.center (side a w.edge) w.level v.key = g.center (side a w.edge) w.level w.key :=
  g.project (same_cell h) a

end Fork

end
end Voronoi.Endpoint
