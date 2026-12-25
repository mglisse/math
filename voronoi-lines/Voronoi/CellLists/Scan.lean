import Voronoi.CellLists.Ends

/-!
# Moving the endpoints of disjoint visits to a traversal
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

variable [Fintype α] [LinearOrder τ]

def Apart (I : Finset ι) (x y : ι → τ) (e : ι → α × α) :=
  ∀ i ∈ I, ∀ j ∈ I, e i = e j → y i < y j → y i < x j

def Ready (I : Finset ι) (x y : ι → τ) (e : ι → α × α) (k : ι → κ) (C D : ℕ) :=
  ∀ J ⊆ I, Apart J x y e → Pays J e y (units J e k) C D

theorem Ready.sub (z : Ready I x y e k C D) (s : J ⊆ I) : Ready J x y e k C D :=
  fun _ m => z _ (m.trans s)

theorem prepare (low : ∀ i ∈ I, w (p i) ≤ w (q i))
    (list₀ : units I e k ≤ K) (runs : RunsOf I (w ∘ q) e k)
    (test : Ready I (w ∘ p) (w ∘ q) e k C D) :
    ∃ A out, A.card ≤ CellLists.toll C*K + CellLists.toll C*K ∧
      (∀ t x, (out t x).card ≤ CellLists.load D) ∧ Lanes.Scan I p q e w A out := by
  obtain ⟨J,s,g,u⟩ := Lanes.pick (x:=w ∘ p) (y:=w ∘ q) e low
  obtain ⟨a⟩ := ends (test _ s g) (runs.sub s)
  obtain ⟨c⟩ := a.larger (Nat.mul_le_mul_left (CellLists.toll C) ((units_sub s e k).trans list₀)) le_rfl
  obtain ⟨A,z,f⟩ := Lanes.scan c (I:=I) (p:=p) u
  exact ⟨A,c.out,z,c.degree,f⟩

end
end Voronoi.CellLists
