import Voronoi.StarInputs.Small

/-!
# Using a spare earlier mark for the base point estimates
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

namespace Input
variable (p : Input S c B R ε x y k I) (b : Setup S c B A K R D ε)
include p b

theorem base (h : R*S.d k ≤ a) : BasePoint S c 1 B x y a := by
  apply b.gap.basePoint p.first _ h
  have d := S.positive_d _ p.first.mem
  rintro z (rfl|rfl)
  · linarith only [p.near,d]
  linarith only [p.near,d,Aspect.span p.first.mem p.first.left p.first.right,
    norm_le_norm_sub_add (S.Q k z) (S.Q k x)]

theorem tiny (i) : Tiny S c (I i) x := b.tiny (p.hit i).mem (p.small i i)

theorem mixed (i) : Mixed S c (I i) x y :=
  b.limits.mixed b.gap.toRoom (p.hit i) (p.tiny b i) (p.base b (p.start i))
    (((p.ready i _ (le_refl _)).1 (p.small i i)).long)

theorem close (q : Input S c B R ε u z l J) (i j) :
    change S (I i) (J j) ≤ 1/4 :=
  b.near (p.mixed b i) (q.mixed b j)

end Input

end
end Voronoi.StarInputs
