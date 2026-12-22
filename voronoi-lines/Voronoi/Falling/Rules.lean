import Voronoi.Falling.Agreement

/-!
# The local angular test for agreeing ends or one common column
-/

namespace Voronoi.Falling

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z z' x' y' : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {a t h w p g : Finset S.label → ℝ}
variable {f : ℕ → ℕ} {root : Finset S.label → Finset S.label}
open Breadth Paths
variable {tag : Keys S n} {axis : Fin n → R3}

variable {obs : Finset S.label → S.label → S.label → S.label → Prop}

namespace Plan
variable (b : Plan S c ε η J h w p tag axis)
include b

theorem test (l : Pinned S w ε s i x y z) (r : Pinned S w ε s j x' y' z')
    (hu : u = x ∨ u = y) (hv : u = x' ∨ u = y')
    (e : tag i z = tag j z') (ok : h i = h j ∨ Agree tag axis i x y) :
    Scales.Tests S J c p i z j z' (axis (tag i z)) := by
  intro t
  have mi := l.hit.mem
  have mj := r.hit.mem
  have a := near l r
  have q := b.ready mi l.mem mj r.mem a t
  have v := l.hit.mem_of hu
  have f := r.hit.mem_of hv
  by_cases eq : h i = h j
  · exact b.same mi l.mem mj r.mem v f a eq e q
  have g : EitherEnd S h w i j := by
    rcases le_total (2*S.d i) (S.d j) with d|d
    · exact .inr ((b.order _ mi _ mj d).lt_of_ne (Ne.symm eq))
    exact .inl (by linarith only [b.toBorrow.small mi,d,S.positive_d _ mi])
  have d := ok.resolve_left eq
  have same : axis (tag i z) = axis (tag i u) := by
    rcases hu with rfl|rfl <;> rcases l.first with rfl|rfl <;> first | rfl | exact d | exact d.symm
  rw [same]
  exact b.shared mi l.mem mj r.mem v f a g q

theorem rules (pin : ∀ ⦃i x y z⦄, obs i x y z → Pinned S w ε s i x y z)
    (mode : ∀ ⦃i j x y z x' y' z'⦄, obs i x y z → obs j x' y' z' →
      h i = h j ∨ Agree tag axis i x y) :
    Scales.Rules S c ε η J p w tag axis s obs (Before S w) := by
  refine ⟨b.toCriteria,b.unit,pin,?_⟩
  intro i j x y z x' y' z' u k a d hu hv l r gap
  have A := pin a
  have D := pin d
  have e := l.trans r.symm
  have g := b.test A D hu hv e (mode a d)
  have f := b.test D A hv hu e.symm (mode d a)
  rw [l] at g
  rw [r] at f
  refine ⟨b.toCriteria.ordered A.hit.mem D.hit.mem ?_ g f,?_⟩
  · exact gap.elim (fun h => .inr (b.scale _ A.hit.mem _ D.hit.mem h)) Or.inl
  rintro rfl eq
  exact b.separate _ A.hit.mem _ D.hit.mem (gap.resolve_right eq.not_lt) eq _ A.mem D.mem

end Plan

end
end Voronoi.Falling
