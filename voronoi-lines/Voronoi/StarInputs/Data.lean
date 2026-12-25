import Voronoi.PinnedRadii.Uniform
import Voronoi.Soft.Outer
import Voronoi.Guard.Cap

/-!
# Local data needed at the small end of a long chord
-/

namespace Voronoi.StarInputs

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder Breadth Paths Bundle Chords Copies PinnedRadii
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N X Y U V W O : R3} {a d r s c θ τ ε δ σ h t A B C D E H K M R : ℝ}
variable {n q : ℕ} {β : Type} {name : S.label → S.label → β}
variable {I J : Fin n → Finset S.label} {g : RayGrid}

structure Setup (S : Sample R3 χ) (c B A K R D ε : ℝ) : Prop where
  gap : Boost c B A K R D 1000000
  pos : 0 < ε
  small : ε ≤ c^2/10000
  limits : Limits c 1 B S
  cap : Common S (1/10)

structure Keys (S : Sample R3 χ) (name : S.label → S.label → β) (K : ℝ) : Prop where
  sl : Locked S name K (slope S)
  vl : Locked S name K (volume S)

theorem Setup.shift (p : Setup S c B A K R D ε) (O : R3) :
    Setup (S.inUnits O one_pos) c B A K R D ε := by
  refine ⟨p.gap,p.pos,p.small,p.limits.shift O,?_⟩
  intro i m x v j d y u
  rw [Guard.normal_shift,Guard.normal_shift]
  exact p.cap _ m _ v _ d _ u

theorem Keys.shift (p : Keys S name K) (O : R3) : Keys (S.inUnits O one_pos) name K := by
  refine ⟨fun _ _ _ _ _ e f => p.sl ⟨e.mem,e.left,e.right,e.ne⟩ ⟨f.mem,f.left,f.right,f.ne⟩,?_⟩
  rw [volume_shift]
  exact fun _ _ _ _ _ e f => p.vl ⟨e.mem,e.left,e.right,e.ne⟩ ⟨f.mem,f.left,f.right,f.ne⟩

/-- All geometric measurements in this structure use the same origin.
The spare observation k precedes every row in the test. -/
structure Input (S : Sample R3 χ) (c B R ε : ℝ) (x y : S.label)
    (k : Finset S.label) (I : Fin n → Finset S.label) : Prop where
  first : S.Hit k x y
  near : ‖S.Q k x‖ ≤ S.d k
  hit : ∀ i, S.Hit (I i) x y
  ready : ∀ i, Soft.UsefulAt S c B ε (I i) x y
  start : ∀ i, R*S.d k ≤ S.d (I i)
  grow : ∀ i j, i < j → R*S.d (I i) ≤ S.d (I j)
  pin : ∀ i, ‖S.Q (I i) x‖ ≤ S.d k
  small : ∀ i j, ‖S.Q (I i) x‖ ≤ ε*S.d (I j)

end
end Voronoi.StarInputs
