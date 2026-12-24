import Voronoi.Axial.Count
import Voronoi.Exponent.PolarAxes
import Voronoi.Exponent.GroupLink

/-!
# Angular observations with a separate reference point at every witness
-/

namespace Voronoi.Axial

open Exponent Exponent.Nearest Exponent.Height
open scoped Classical
noncomputable section

open Set
variable {ι : Type} {a b c d i j : ι} {V : Finset ι} {E : Finset (ι × ι)}
variable {f g : Frame R3} {L : ι → Site R3}
variable {N O P Q u v w X Y : R3}
variable {x y s t r R D H J K M A B C α β γ ε η θ τ σ δ ρ : ℝ}
variable {F : Format} {n m : ℕ} {l₀ z₀ : Fin n → ℝ}
variable {l₁ z₁ : Fin m → ℝ} {S : ι → Site R3} {G : ι → ι → Prop}

/-- Distances to the other sites are measured from Q. Only the two
winners need their actual contact points close to Q. -/
structure Spot (V : Finset ι) (L : ι → Site R3) (N : R3) (a b : ι) (ε : ℝ)
    (X Q : R3) : Prop where
  height : 0 < z N (X-Q)
  pos : 0 < Polar.slope N (X-Q)
  cap : Polar.slope N (X-Q) ≤ ε
  small : ∀ i, i = a ∨ i = b → dist ((L i).foot X) Q ≤ ε*‖h N (X-Q)‖
  near : ∀ i ∈ V, ‖(L i).residual Q‖ ≤ ε*‖h N (X-Q)‖
  tie : (L b).score X = (L a).score X
  strict : ∀ i ∈ V, i ≠ a → i ≠ b → (L i).score X < (L a).score X

namespace Spot
variable (U : Spot V L N a b ε X Q)
include U

theorem flip : Spot V L N b a ε X Q :=
  ⟨U.height,U.pos,U.cap,fun _ e => U.small _ e.symm,U.near,U.tie.symm,
    fun _ m p q => (U.strict _ m q p).trans_eq U.tie.symm⟩

theorem read : Polar.Reading (fun i => (L i).inUnits Q 1) N ε (X-Q) a b := by
  refine ⟨U.height,U.pos,U.cap,?_⟩
  intro i e
  rw [Site.translated]
  exact U.small _ e

theorem face (same : ∀ i, (L i).Same (S i)) : Spot V S N a b ε X Q := by
  refine ⟨U.height,U.pos,U.cap,?_,?_,?_,?_⟩
  · intro i e
    rw [(same i).foot]
    exact U.small _ e
  · intro i m
    rw [Site.residual,(same i).foot]
    exact U.near i m
  · rw [(same b).score,(same a).score,U.tie]
  · intro i m p q
    rw [(same i).score,(same a).score]
    exact U.strict _ m p q

theorem tilt (unit : ‖N‖ = 1) (small : ε ≤ 1) (e : i = a ∨ i = b) :
    |inner ℝ (L i).u N| ≤ 2*Polar.slope N (X-Q) :=
  U.read.tilt unit small e (j:=(L i).inUnits Q 1) ⟨rfl,.inl rfl⟩

end Spot

namespace Spot
variable (U : Spot V L f.N a b ε X Q)
include U

theorem axis (pe : 0 < ε) (sm : ε ≤ 1/100)
    (mesh : ‖Polar.ray f.N (X-Q)-f.T‖ < ε)
    (e : i = a ∨ i = b) (front : 0 ≤ inner ℝ (L i).u f.e)
    (ti : |inner ℝ (L i).u f.N| ≤ ε*Polar.slope f.N (X-Q)) :
    ‖(L i).u-f.e‖ ≤ 16*ε := by
  obtain ⟨r,t,x,p⟩ := U.read.patch (by linarith only [sm]) mesh
  exact p.near (j:=(L i).inUnits Q 1) U.pos (U.cap.trans (by linarith only [sm])) pe (U.read.small i e) front ti

theorem ray (sm : ε ≤ 1/100) (mesh : ‖Polar.ray f.N (X-Q)-f.T‖ < ε) :
    Ray f X Q (z f.N (X-Q)) (Polar.slope f.N (X-Q)) := by
  obtain ⟨r,t,x,p⟩ := U.read.patch (by linarith only [sm]) mesh
  have h₀ : z f.N (X-Q) = r := by
    rw [alt,real_inner_comm,p.atQuery,real_inner_smul_left,f.VN,mul_one]
  refine ⟨U.height,U.pos,U.cap.trans sm,?_,?_⟩
  · rw [← horizontal,p.size,h₀]
    linarith only [mul_pos p.pos U.pos]
  · have a : inner ℝ (X-Q) f.T = r*t := by rw [p.atQuery,real_inner_smul_left,f.VT]
    rw [a,h₀]
    linarith only [mul_le_mul_of_nonneg_left p.low p.pos.le,mul_pos p.pos U.pos]

end Spot

end
end Voronoi.Axial
