import Voronoi.Sight.Select

/-!
# Summing at the chosen directions or at separated diameters
-/

namespace Voronoi.Sight

open Origins Revisits Fine Depot Finset Timeline Tickets Branches Lanes
open scoped Classical
noncomputable section

variable {α β γ δ ι κ τ ν : Type}
variable {I J : Finset ι} {i j u v : ι}
variable {p q r s : ι → γ} {e : ι → α × α} {k : ι → κ}
variable {f : ι → β} {w w' : γ → τ} {a : Trio ι α}
variable {b n D K L h m F N : ℕ}
variable {R : ι → ι → Prop} {G : ι → Prop} {d t : ι → γ}
variable {g : ι → ν} {u : ι → δ}
open Repetition
variable [Fintype α]

/-- Only one repeated-name test on each of the three roles and
one local bound are used. -/
def Stage (a : Trio ι α) (h N : ℕ) (I : Finset ι) :=
  ∃ (τ : Type) (_ord : LinearOrder τ) (y : ι → τ) (b D : ℕ),
    Allowed h N b D ∧ (∀ r, Recurs I y (a.pair r) (fun _ => ()) b D) ∧ a.Local I y N

def firstCost (N : ℕ) := N*(3*(N+N+N)+6*N)

theorem first_small {u : ℕ → ℕ} (a : Small u) : Small (fun h => firstCost (u h)) :=
  a.mul (((Small.const 3).mul ((a.add a).add a)).add ((Small.const 6).mul a))

theorem Stage.count (z : Stage a h N I) (ok : a.Valid I) (sz : I.card ≤ 2^h) :
    I.card ≤ a.width I * firstCost N := by
  obtain ⟨τ,ord,y,b,D,c,g,l⟩ := z
  refine (Tickets.stage ok sz (by have := c.1; omega : 0 < b) g l).trans (Nat.mul_le_mul_left _ ?_)
  unfold Tickets.each firstCost
  have := c.2.2
  gcongr
  exact c.cells

omit [Fintype α] in
/-- At one angular time, each pair has just one band. Apply
the single-band bound separately and add the three list sizes. -/
theorem local_bands (u : a.Local I f N)
    (fix : ∀ r, ∀ ⦃i⦄, i ∈ I → ∀ ⦃j⦄, j ∈ I →
      a.pair r i = a.pair r j → p i = p j → f i = f j) :
    a.Local I p N := by
  intro J j same
  have price (r) : units J (a.pair r) f ≤ (J.image (a.pair r)).card := by
    refine store ?_
    intro i m x n e
    exact Prod.ext e (fix r (j m) (j n) e (same i m x n))
  exact (u.sub j).count.trans (Nat.mul_le_mul_right _
    (Nat.add_le_add (Nat.add_le_add (price none) (price (some false))) (price (some true))))

theorem chosen (z : Select I N (Stage a h N)) (ok : a.Valid I) (sz : I.card ≤ 2^h) :
    I.card ≤ a.width I * (firstCost N*N) := by
  rw [← mul_assoc]
  exact z.pay fun _ j _ v =>
    (v.count (ok.sub j) ((card_le_card j).trans sz)).trans
      (Nat.mul_le_mul_right _ (Trio.width_sub j _))

end
end Voronoi.Sight
