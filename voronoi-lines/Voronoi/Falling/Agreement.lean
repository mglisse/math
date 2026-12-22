import Voronoi.Falling.Compare

/-!
# A single repeated edge determines when the ends may be exchanged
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

abbrev Pinned (S : Sample R3 χ) (w : Finset S.label → ℝ) (ε s : ℝ)
    (i : Finset S.label) (x y z : S.label) :=
  Pin S (ε/100000) s (w i) i x y z

theorem near (l : Pinned S w ε s i x y z) (r : Pinned S w ε s j x' y' z') :
    ‖S.Q j z'-S.Q i z‖ ≤ 2*(ε/100000)*w i := by
  linarith only [norm_sub_le (S.Q j z') (S.Q i z),l.near,r.near,l.small]

def Agree (tag : Keys S n) (axis : Fin n → R3) (i : Finset S.label) (x y : S.label) :=
  axis (tag i x) = axis (tag i y)

def Before (S : Sample R3 χ) (w : Finset S.label → ℝ) (i j : Finset S.label) :=
  2*w i ≤ w j ∨ Guard.band S i < Guard.band S j

namespace Plan
variable (b : Plan S c ε η J h w p tag axis)
include b

/-- For repetitions of one edge we do not yet know the order of the
radii. The actual change of normal is large in all three cases. -/
theorem repeated (l : Pinned S w ε s i x y z) (r : Pinned S w ε s j x y z)
    (o : Before S w i j) : Ready S (p i) i z j z := by
  have mi := l.hit.mem
  have mj := r.hit.mem
  rcases lt_or_ge (Guard.band S i) (Guard.band S j) with lt|le
  · exact b.ready mi l.mem mj r.mem (near l r) (.inl (b.bands _ mi _ mj lt))
  have g : 2*w i ≤ w j := o.resolve_right le.not_gt
  rcases le.eq_or_lt with same|lt
  · have d := b.reach mi (near l r)
    rw [norm_sub_rev] at d
    have low : ¬J*w i ≤ ‖S.Q i z-S.Q j z‖ := by
      linarith only [d,mul_le_mul_of_nonneg_right b.setup.high (b.pos mi).le,b.pos mi]
    have a := (b.separate _ mi _ mj g same.symm _ l.mem r.mem).resolve_left low
    have v := mul_le_mul_of_nonneg_right b.setup.high (b.pt _ mi).le
    have t := mul_le_mul_of_nonneg_right (within_band mi mj same.symm)
      (norm_nonneg (normal S i z-normal S j z))
    constructor <;> linarith only [a,v,t,b.pt _ mi]
  have z₀ := b.ready mj r.mem mi l.mem (near r l) (.inl (b.bands _ mj _ mi lt))
  have t := (b.scale _ mi _ mj g).le b.setup (b.pt _ mi) (b.pt _ mj)
  unfold Ready at z₀ ⊢
  rw [norm_sub_rev]
  exact ⟨t.trans z₀.2,t.trans z₀.1⟩

theorem agreement (l : Pinned S w ε s i x y z) (r : Pinned S w ε s j x y z)
    (o : Before S w i j) (e : EitherEnd S h w i j) : Agree tag axis i x y := by
  have d := b.repeated l r o
  have g := b.shared l.hit.mem l.mem r.hit.mem r.mem l.hit.left r.hit.left (near l r) e d
  have k := b.shared l.hit.mem l.mem r.hit.mem r.mem l.hit.right r.hit.right (near l r) e d
  rcases b.signs (tag i x) (tag i y) with same|opp
  · exact same
  have v := g.sign
  rw [opp,inner_neg_left,inner_neg_left] at v
  have t := pos_of_mul_pos_right ((b.pt _ l.hit.mem).trans_le d.1) (S.positive_r _ l.hit.mem).le
  exfalso
  linarith only [v,k.sign,t]

theorem exception (l : Pinned S w ε s i x y z) (r : Pinned S w ε s j x y z)
    (o : Before S w i j) (d : ¬Agree tag axis i x y) :
    w i < 100000000*S.d j ∧ h i = h j := by
  have e : ¬EitherEnd S h w i j := fun k => d (b.agreement l r o k)
  have f := not_le.mp fun u => e (.inl u)
  have a : 2*S.d i ≤ S.d j := by
    linarith only [f,b.toBorrow.small l.hit.mem,S.positive_d _ l.hit.mem]
  exact ⟨f,le_antisymm (le_of_not_gt (fun u => e (.inr u))) (b.order _ l.hit.mem _ r.hit.mem a)⟩

end Plan

end
end Voronoi.Falling
