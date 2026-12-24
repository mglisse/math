import Voronoi.Origins.Group
import Voronoi.Exponent.Dyadic

/-!
# The dyadic distance of a point located up to a small relative error
-/

namespace Voronoi.Origins

open Revisits Fine Depot Finset Timeline Tickets Branches Lanes
open scoped Classical
noncomputable section

variable {α β γ δ ι κ τ ν : Type}
variable {I J : Finset ι} {i j u v : ι}
variable {p q r s : ι → γ} {e : ι → α × α} {k : ι → κ}
variable {f : ι → β} {w w' : γ → τ} {a : Trio ι α}
variable {b n D K L h m F N : ℕ}
variable {R : ι → ι → Prop} {G : ι → Prop} {d t : ι → γ}
variable {g : ι → ν} {u : ι → δ}
open Repetition Heavy
variable [PartialOrder γ]
open Exponent.Nearest
variable {X : Type} [PseudoMetricSpace X]
variable {x : ι → X} {o : X} {S : ℝ} {Y W A B T : ι → ℝ}

theorem adjacent {x y : ℝ} (py : 0 < y) (q : y ≤ 2*x) :
    Dyadic.idx y ≤ Dyadic.idx x + 1 := by
  by_contra! h
  have m : (2:ℝ)^(Dyadic.idx x + 1 + 1) ≤ y :=
    (zpow_le_zpow_right₀ (by norm_num) (by omega)).trans (Dyadic.lower py)
  rw [zpow_add₀ (by norm_num : (2:ℝ) ≠ 0),zpow_one] at m
  linarith only [m,q,Dyadic.upper x]

def row (x : ι → X) (o : X) (i : ι) := Dyadic.idx (dist (x i) o)

theorem rows (x : ι → X) (o : X)
    (pos : ∀ i ∈ I, 0 < dist (x i) o)
    (ratio : ∀ i ∈ I, ∀ j ∈ I, dist (x j) o ≤ 2*dist (x i) o) :
    (I.image (row x o)).card ≤ 2 := by
  rcases I.eq_empty_or_nonempty with z|ne
  · simp [z]
  obtain ⟨i,m,l⟩ := exists_min_image I (row x o) ne
  have q : I.image (row x o) ⊆ {row x o i,row x o i + 1} := by
    intro w b
    obtain ⟨j,n,rfl⟩ := mem_image.mp b
    have u : row x o j ≤ row x o i + 1 := adjacent (pos j n) (ratio i m j n)
    have v := l j n
    simp only [mem_insert,mem_singleton]
    omega
  exact (card_le_card q).trans ((card_insert_le ..).trans (by simp))

/-- The locator can be the center of the coarse cell or any
position in its subtree. -/
theorem parts (o : X) (far : ∀ i ∈ I, 100*W i < dist (x i) o)
    (pos : ∀ i ∈ I, 0 < W i)
    (loc : ∀ J ⊆ I, (∀ i ∈ J, ∀ j ∈ J, e i = e j ∧ k i = k j) →
      ∀ i ∈ J, ∀ j ∈ J, dist (x i) (x j) ≤ 4*W i + 4*W j) :
    Parts I e k (row x o) 2 := by
  intro J j u
  apply rows
  · intro i m
    linarith only [pos i (j m),far i (j m)]
  intro i m t n
  linarith only [far i (j m),far t (j n),dist_triangle (x t) (x i) o,
    loc _ j u t n i m,dist_nonneg (x:=x i) (y:=o)]

end
end Voronoi.Origins
