import Voronoi.Joint.Test

/-!
# The event hypothesis in the two local orders
-/

namespace Voronoi.Joint

open Finset Timeline Endpoint Log Exponent.Spatial Orders.Space
open scoped Classical
noncomputable section

variable {α β γ ι κ : Type} {s t l k m n b C D L r h : ℕ}
variable {u : ι → ℕ} {i j w : ι}

namespace Family

variable {f : Family u α β} {d : α → Bool} {v : γ → α} {name : γ × γ → β}
variable {U : Finset (γ × γ)}
variable {A : β → Finset ι} {P : α → Finset ι} {e : γ × γ}
variable [Fintype ι] [LinearOrder ι]

def active (U : Finset (γ × γ)) (name : γ × γ → β) (A : β → Finset ι) (e : γ × γ) :=
  if e ∈ U then A (name e) else ∅

omit [Fintype ι] [LinearOrder ι] in
theorem member : i ∈ active U name A e ↔ e ∈ U ∧ i ∈ A (name e) := by
  by_cases q : e ∈ U <;> simp [active,q]

theorem Matching.comparable (g : f.Matching U v name) (s : f.Select d A P) :
    Matches u (f.coord d ∘ v) (active U name A) := by
  intro e i mi j mj h a
  obtain ⟨he,ii⟩ := member.mp mi
  have jj := (member.mp mj).2
  have neq : u i ≠ u j := fun r => h (s.unique _ ii jj r)
  have x := s.used _ _ ii
  have y := s.used _ _ jj
  have t := f.path (x.trans y.symm) a _ (min_le_left (u i) (u j)) (min_le_right ..)
  rw [x,← g.ports _ he a] at t
  exact (f.tree _).apart _ neq t

theorem Matching.paid (g : f.Matching U v name) (s : f.Select d A P)
    (G : Grid (f.coord d ∘ v))
    (ord : ∀ x i j, G.clock x i ≤ G.clock x j ↔ f.coord d (v x) i ≤ f.coord d (v x) j) :
    G.Due (active U name A) (P ∘ v) := by
  intro e a i mi j mj lt
  obtain ⟨he,ii⟩ := member.mp mi
  have jj := (member.mp mj).2
  have ne : i ≠ j := by rintro rfl; exact lt.ne rfl
  have x := s.used _ _ ii
  have y := s.used _ _ jj
  have l : u i < u j := by
    rcases lt_or_gt_of_ne (show u i ≠ u j from fun r => ne (s.unique _ ii jj r)) with l|l
    · exact l
    have q := (f.increasing d a (y.trans x.symm) l).le
    rw [y,← g.ports _ he a] at q
    exact (lt.not_ge ((ord _ _ _).mpr q)).elim
  have r := s.due _ a i ii j jj l
  dsimp only at r
  rw [← g.ports _ he a] at r
  obtain ⟨k,km,l₁,l₂⟩ := r
  exact ⟨k,km,(ord _ _ _).mpr l₁,(ord _ _ _).mpr l₂⟩

end Family

end
end Voronoi.Joint
