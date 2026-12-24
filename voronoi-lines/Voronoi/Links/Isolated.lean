import Voronoi.Links.Layers
import Voronoi.Bisectors

/-!
# Transfer isolation from a four-line tie to two equations on a sheet
-/

namespace Voronoi.Links

open Finset Filter Exponent Exponent.Count Nearest Arbitrary Shadow Germ Bisectors
open scoped Classical Topology
noncomputable section

variable {α : Type} [LinearOrder α] [Fintype α] {L : α → Site R3}
variable {M U F G : Finset (Finset α)} {S T W : Finset α}
variable {X : Finset α → R3} {c : α → Fin 4} {e : α × α} {i j k l : α}
variable {n m d r s p h : ℕ} {f : ℕ → ℕ}

def IsolatedAt (L : α → Site R3) (M : Finset (Finset α)) (X : Finset α → R3) :=
  ∀ W ∈ M, Isolated (ties L W) (X W)

def Ready (L : α → Site R3) (W : Finset α) (e : α × α) (Y : R3) :=
  ∀ k ∈ W, k ≠ e.1 → k ≠ e.2 → Strong (L e.1) (L e.2) (L k) Y

def part (L : α → Site R3) (M : Finset (Finset α)) (X : Finset α → R3) (e : α × α) :=
  (occurrences M e).filter fun W => Ready L W e (X W)

open Envelope

def competitors (L : α → Site R3) (e : α × α) (C : Sheet) (k : α) : Obstacle :=
  ⟨C,L e.1,L k⟩

omit [Fintype α] in
theorem remaining (w : W.card = 4) (q : e ∈ two W) :
    ∃ i ∈ W \ {e.1,e.2}, ∃ j ∈ W \ {e.1,e.2}, W \ {e.1,e.2} = {i,j} := by
  obtain ⟨a,b,c⟩ := mem_two.mp q
  have sub : ({e.1,e.2} : Finset α) ⊆ W := insert_subset a (singleton_subset_iff.mpr b)
  have size : (W \ {e.1,e.2}).card = 2 := by rw [card_sdiff_of_subset sub,w]; simp [c.ne]
  obtain ⟨i,j,_,g⟩ := card_eq_two.mp size
  exact ⟨i,by rw [g];simp,j,by rw [g];simp,g⟩

variable {C : Sheet} {t z : ℝ}

omit [Fintype α] in
theorem tie_on (c : Chart (L e.1) (L e.2) C)
    (o : W \ {e.1,e.2} = {i,j})
    (a : (competitors L e C i).test t z = 0)
    (b : (competitors L e C j).test t z = 0) : C.point t z ∈ ties L W := by
  have g (k) (m : k ∈ W) : (L k).score (C.point t z) = (L e.1).score (C.point t z) := by
    by_cases h : k ∈ ({e.1,e.2} : Finset α)
    · rcases mem_insert.mp h with rfl|u
      · rfl
      · rw [mem_singleton.mp u]; exact (c.tie _ _).symm
    have d : k ∈ W \ {e.1,e.2} := mem_sdiff.mpr ⟨m,h⟩
    rw [o,mem_insert,mem_singleton] at d
    rcases d with rfl|rfl
    · exact sub_eq_zero.mp a
    · exact sub_eq_zero.mp b
  exact fun k m l p => (g k m).trans (g l p).symm

omit [Fintype α] in
theorem isolated (c : Chart (L e.1) (L e.2) C)
    (o : W \ {e.1,e.2} = {i,j})
    (h : Isolated (ties L W) (C.point t z)) :
    Envelope.Alone (competitors L e C i) (competitors L e C j) t z := by
  have cut : Tendsto (fun u : ℝ × ℝ => C.point u.1 u.2) (𝓝 (t,z)) (𝓝 (C.point t z)) :=
    C.cont.continuousAt
  filter_upwards [cut.eventually h] with y eq a b
  exact Prod.ext_iff.mpr (c.inj _ _ _ _ (eq (tie_on c o a b)))

end
end Voronoi.Links
