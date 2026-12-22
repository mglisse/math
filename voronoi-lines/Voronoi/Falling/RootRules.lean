import Voronoi.Falling.Root

/-!
# Using the last occurrence in the test on the roots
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

variable {A₀ : Finset S.label → Prop}

/-- Either the width band is common to the test or the same pair wins
once more, in a band strictly below every band used by the test. -/
structure Reserved (S : Sample R3 χ) (h : Finset S.label → ℝ)
    (A₀ : Finset S.label → Prop) (ε s : ℝ) (i : Finset S.label) (x y z : S.label) : Prop
    extends Pinned S S.d ε s i x y z where
  active : A₀ i
  extra : (∀ j, A₀ j → h i = h j) ∨
    ∃ k, Pinned S S.d ε s k x y z ∧ ∀ j, A₀ j → h k < h j

namespace RootTest
variable (b : RootTest S c ε η J a t h w tag axis)
include b

theorem later (v : Reserved S h A₀ ε s i x y z)
    (d : ∃ j, A₀ j ∧ h i ≠ h j) (r : u = x ∨ u = y)
    (mj : j ∈ S.M) (l : A₀ j) :
    1000*‖(S.L u).residual (S.Q i z)‖ ≤ ε*h j := by
  obtain ⟨_,m,e⟩ := d
  obtain ⟨k,g,lt⟩ := v.extra.resolve_left (fun f => e (f _ m))
  have small : ‖S.Q i z-S.Q k z‖ ≤ S.d k := by
    linarith only [near g v.toPin,S.positive_d _ g.hit.mem,
      mul_le_mul_of_nonneg_right (b.setup.ec.trans b.setup.cap) (S.positive_d _ g.hit.mem).le]
  have cost := FixedWidth.later b.toMeasurements b.near g.hit.mem g.mem (g.hit.mem_of r) small
  linarith only [cost,b.gap _ mj _ g.hit.mem (lt _ l),
    mul_pos (b.pa _ g.hit.mem) (S.positive_d _ g.hit.mem)]

theorem join (v : Reserved S h A₀ ε s i x y z) (v' : Reserved S h A₀ ε s j x' y' z')
    (r : u = x ∨ u = y) (r' : u = x' ∨ u = y') (eq : tag i z = tag j z') :
    bridge S (a i) (ε/100*S.d i) i z j z' u := by
  have mi := v.hit.mem
  have mj := v'.hit.mem
  refine Span.project (show (i,u) ∈ ({(i,z),(i,u),(j,z')} : Finset (Contact S)) by simp)
    (by linarith only [near v.toPin v'.toPin,mul_pos b.setup.pe (S.positive_d _ mi)]) ?_
  change ‖Height.h (S.L u).u (S.Q j z'-S.Q i z)‖ ≤ _
  have g : ‖Height.h (S.L u).u (S.Q j z'-S.Q i z)‖ ≤ ε/100*h i := by
    by_cases e : h i = h j
    · exact b.close _ mi _ v.mem _ mj _ v'.mem _ (v.hit.mem_of r) (v'.hit.mem_of r') e eq
    rw [Scales.residual_sub]
    refine (norm_sub_le ..).trans ?_
    linarith only [b.later v ⟨_,v'.active,e⟩ r mi v.active,
      b.later v' ⟨_,v.active,Ne.symm e⟩ r' mi v.active,mul_pos b.setup.pe (b.pos _ mi)]
  linarith only [g,mul_le_mul_of_nonneg_left (b.width _ mi).1 b.setup.pe.le]

theorem compare (v : Reserved S h A₀ ε s i x y z) (v' : Reserved S h A₀ ε s j x' y' z')
    (r : u = x ∨ u = y) (r' : u = x' ∨ u = y') (eq : tag i z = tag j z') :
    Scales.Tests S J c (fun i => t i/2) i z j z' (axis (tag i z)) := by
  intro l
  refine b.respond _ v.hit.mem _ v.mem _ v'.hit.mem _ v'.mem _ (v.hit.mem_of r)
    (b.join v v' r r' eq) l _ ?_
  rw [sub_self,norm_zero,mul_zero]
  linarith only [mul_pos b.setup.pe (b.pt _ v.hit.mem)]

theorem rules (s : ℝ) (A₀ : Finset S.label → Prop) :
    Scales.Rules S c ε η J (fun i => t i/2) S.d tag axis s (Reserved S h A₀ ε s)
      (fun i j => 2*w i ≤ w j) := by
  refine ⟨b.toRoot.criteria,b.unit,fun _ _ _ _ v => v.toPin,?_⟩
  intro i j x y z x' y' z' u k l e r r' f g gap
  have a := b.compare l e r r' (f.trans g.symm)
  have v := b.compare e l r' r (g.trans f.symm)
  rw [f] at a
  rw [g] at v
  refine ⟨b.toRoot.criteria.ordered l.hit.mem e.hit.mem (.inr (b.jump _ l.hit.mem _ e.hit.mem gap))
    a v,?_⟩
  rintro rfl band
  exact b.apart _ l.hit.mem _ e.hit.mem gap band _ l.mem e.mem

end RootTest

end
end Voronoi.Falling
