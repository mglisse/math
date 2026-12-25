import Voronoi.LongStars.Constant
import Voronoi.BroadRows.Samples
import Voronoi.Precision.Geometry

/-!
# A common reduction for rules that depend on the contacts
-/

namespace Voronoi.ThinSamples

open Finset Exponent Exponent.Count Exponent.Nearest Tier Budget Orders Short Transverse ContactOrder Breadth Paths
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {A B C D G H K M R c ε η δ ξ z : ℝ} {N : R3}
variable {P : Sample R3 (some d) → Prop} {D₀ : DiameterRows.Scheme d}
variable {a t : Finset S.label → ℝ}

def Framed (D₀ : DiameterRows.Scheme d) (c : ℝ) (S : Sample R3 (some d)) :=
  EqualBoxes.Tall D₀ S ∧ ∃ a t, Paths.Group S c 0 a t

def Narrow (c : ℝ) (S : Sample R3 (some d)) :=
  ∃ a t, Measurements S a t ∧ ∀ i ∈ S.M, 64*a i ≤ c

def Directed (c : ℝ) (S : Sample R3 (some d)) :=
  ∃ a t, Measurements S a t ∧ (∀ i ∈ S.M, 64*a i ≤ c) ∧ Aligned S c ∧ Near S a

def Invariant (P : Sample R3 (some d) → Prop) :=
  ∀ S, P S → ∀ N, P (Bundle.orient S N)

theorem Framed.sub (p : Framed D₀ c S) {I : Finset (Finset S.label)} (s : I ⊆ S.M) :
    Framed D₀ c (S.within I s) := by
  obtain ⟨t,a,w,q⟩ := p
  exact ⟨t.sub s,a,w,q.sub s⟩

theorem Framed.and (p : NamedPrice.Hereditary P) (D₀ : DiameterRows.Scheme d) (c : ℝ) :
    NamedPrice.Hereditary (fun S => P S ∧ Framed D₀ c S) :=
  fun _ h _ s => ⟨p _ h.1 _ s,h.2.sub s⟩

theorem narrow (g : Measurements S a t) (u : ∀ i ∈ S.M, 64*a i ≤ c)
    {i : Finset S.label} (m : i ∈ S.M) : 4*S.d i ≤ c*S.r i := by
  have v := S.positive_r _ m
  linarith only [g.short m,mul_le_mul_of_nonneg_right (u _ m) v.le,mul_pos (g.pa _ m) v]

end
end Voronoi.ThinSamples
