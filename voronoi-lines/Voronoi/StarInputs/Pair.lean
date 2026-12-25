import Voronoi.StarInputs.Reserve

/-!
# Cross comparisons required at a single star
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
variable {I' J' : Fin (PinnedRadii.count g n) → Finset S.label} {m₀ : PinnedRadii.Color g n}

/-- Diameter gaps are the only comparisons between different lists
needed in addition to the tests on each list separately. -/
structure Gaps (S : Sample R3 χ) (R : ℝ) (k l : Finset S.label)
    (I J : Fin n → Finset S.label) : Prop where
  start : ∀ i, R*S.d k ≤ S.d (J i)
  first : ∀ i, R*S.d l ≤ S.d (I i)
  gap : ∀ i j, i < j → R*S.d (I i) ≤ S.d (J j)
  back : ∀ i j, i < j → R*S.d (J i) ≤ S.d (I j)

theorem Input.pair (p : Input S c B R ε x y k I') (q : Input S c B R ε x z l J')
    (b : Setup S c B A K R D ε) (t : Gaps S R k l I' J') :
    Link S c B A K R x y z I' J' := by
  refine ⟨p.prepared b,q.prepared b,t.gap,t.back,?_,fun j => (p.base b (t.start j)).right,?_,?_⟩
  · intro i j
    exact (q.pin j).trans (b.gap.le (S.positive_d _ q.first.mem)
      (S.positive_d _ (p.hit i).mem) (t.first i))
  · intro i j
    exact (b.cap _ (p.hit i).mem _ (p.hit i).left _ (q.hit j).mem _ (q.hit j).left).trans
      (by norm_num)
  intro i j
  exact (q.close b p j i).trans (by norm_num)

theorem Input.radii (p : Input S c B R ε x y k I') (q : Input S c B R ε x z l J')
    (b : Setup S c B A K R D ε) (t : Gaps S R k l I' J')
    (u : Coded g n S c B x y I' m₀) (v : Coded g n S c B x z J' m₀)
    (a : Keys S name K) (h : name x y = name x z) {i j : Fin n} (lt : i < j) :
    1000000*S.r (I' (takeRow m₀ i)) ≤ S.r (J' (takeRow m₀ j)) :=
  b.gap.radii (p.pair q b t) u v a.sl a.vl h lt

end
end Voronoi.StarInputs
