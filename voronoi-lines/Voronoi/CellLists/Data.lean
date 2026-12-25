import Voronoi.Lanes.File
import Voronoi.FourthGrid.Price

/-!
# An event bound on occupied times
-/

namespace Voronoi.CellLists

open Finset Timeline Tickets Branches Runs
open scoped Classical
noncomputable section

variable {α β γ δ ι κ τ ν : Type}
variable {I J : Finset ι} {i j u v : ι}
variable {p q : ι → γ} {e : ι → α × α} {k : ι → κ}
variable {x y : ι → τ} {w w' : γ → τ}
variable {b n C D K L h m N F : ℕ}

def entries (I : Finset ι) (e : ι → α × α) (t : ι → τ) (a : α × α) :=
  (I.filter fun i => e i = a).image t

theorem mem_entries {a : α × α} {t : ι → τ} {r : τ} :
    r ∈ entries I e t a ↔ ∃ i ∈ I, e i = a ∧ t i = r := by
  simp only [entries,mem_image,mem_filter,and_assoc]

variable [LinearOrder τ]

/-- Every occupied time is represented, with no gaps or duplicate copies. -/
structure Clock (I : Finset ι) (x : ι → τ) {ν : Type} [LinearOrder ν] (t : ι → ν) : Prop where
  onto : ∀ a, ∃ i ∈ I, t i = a
  order : ∀ i ∈ I, ∀ j ∈ I, t i ≤ t j ↔ x i ≤ x j

/-- K counts the initial pairs with their names. The remaining factors
charge names and separating events respectively. -/
def Pays [Fintype α] (I : Finset ι) (e : ι → α × α) (x : ι → τ) (K C D : ℕ) :=
  ∀ (ν : Type) [Fintype ν] [LinearOrder ν] [Nonempty ν] (t : ι → ν),
    Clock I x t → Rounding.Budget (entries I e t) (C*K) D

def toll (C : ℕ) := 2*(16*(C+1)+1)
def load (D : ℕ) := 8*Rounding.scale D
def size (C F : ℕ) := (toll C*4)*(2*(F+1))

end
end Voronoi.CellLists
