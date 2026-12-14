import Voronoi.LinearSlice.Mesh

/-!
# Using the first occurrence to control every line offset
-/

namespace Voronoi.LinearSlice

open Exponent Nearest LiftedSlice Log.Wall Reach Finset Exponent.Count Short
open scoped Classical
noncomputable section

variable {α β : Type} {b n m k q l h : ℕ}
variable {X Y P Q U W D : R3} {p a z H r t : ℝ} {M : Site R3}
variable {A : α → Site R3} {V : Finset α} {s : α → Bool} {i j c d : α}
variable {f : View}
variable {F T : α → α → Prop} {left : α → Prop} {L R B : Fin b → ℝ}

variable {t' : Fin b}

structure Scales (L R : Fin b → ℝ) : Prop where
  pos : ∀ t, 0 < L t
  cap : ∀ t, L t ≤ R t
  gaps : ∀ ⦃t u⦄, t < u → 100*R t < L u

def after (R : Fin b → ℝ) (t : Fin b) := 2*R t
def squared (L : Fin b → ℝ) (t : Fin b) := L t ^ 2

namespace Scales

variable (v : Scales L R)
include v

theorem large (t : Fin b) : 0 < R t := (v.pos _).trans_le (v.cap _)

theorem strict : StrictMono (after R) := by
  intro t u e
  unfold after
  linarith only [v.large t,v.gaps e,v.cap u]

theorem gap ⦃t u⦄ (e : t < u) : squared R t < squared L u :=
  pow_lt_pow_left₀ (by linarith only [v.large t,v.gaps e]) (v.large t).le (by decide)

theorem before (unit : ‖U‖ = 1) (r : ‖M.foot X‖^2 ≤ squared R t') :
    inner ℝ (M.foot X) U < after R t' := by
  have g := (abs_le.mp (abs_real_inner_le_norm (M.foot X) U)).2
  rw [unit,mul_one] at g
  have d : ‖M.foot X‖ ≤ R t' := le_of_sq_le_sq r (v.large _).le
  unfold after
  linarith only [v.large t',g,d]

omit v in
theorem above {a : Bool} (unit : ‖U‖ = 1) (p : PointsTo U (aimed a M))
    (w : side a (M.station X)) (d : 100*‖M.p‖ < L t')
    (r : squared L t' ≤ ‖M.foot X‖^2) :
    L t' < 3*inner ℝ (M.foot X) U := by
  have e : L t' ≤ ‖M.foot X‖ := le_of_sq_le_sq r (norm_nonneg _)
  exact e.trans_lt (advance unit p w (d.trans_le e))

theorem follows {a : Bool} (unit : ‖U‖ = 1) (p : PointsTo U (aimed a M))
    (w : side a (M.station X)) (d : 100*‖M.p‖ < L t')
    (r : ‖M.foot X‖^2 ∈ Set.Icc (squared L t') (squared R t')) :
    Track U (after R) M t' X := by
  refine ⟨up p,v.before unit r.2,?_⟩
  intro z l
  unfold after
  linarith only [v.gaps l,v.large z,Scales.above unit p w d r.1]

end Scales

structure Range (A : α → Site R3) (V : Finset α) (s : α → Bool) (L R : Fin b → ℝ)
    (i j : α) : Prop where
  a : ∀ t, 100*‖(A i).p‖ < L t
  b : ∀ t, 100*‖(A j).p‖ < L t
  win : ∀ t, ∃ X, Log.Occurs A V s i j X (squared L t) (squared R t)

theorem Range.both (w : Range A V s L R i j) (v : Scales L R) (unit : ‖U‖ = 1)
    (left : PointsTo U (aimed (s i) (A i))) (right : PointsTo U (aimed (s j) (A j)))
    (t : Fin b) : ∃ X, Both U A V s (squared L) (squared R) (after R) i j t X := by
  obtain ⟨X,p⟩ := w.win t
  exact ⟨X,p,v.follows unit left p.win.first (w.a t) p.left,
    v.follows unit right p.win.second (w.b t) p.right⟩

theorem Range.straddles (w : Range A V s L R i j) (v : Scales L R) (unit : ‖U‖ = 1)
    (left : PointsTo U (aimed (s i) (A i))) (right : PointsTo (-U) (aimed (s j) (A j)))
    (t : Fin b) :
    Log.Sweep.through ⟨U,0⟩ A V s i j (squared L t) (squared R t) := by
  obtain ⟨X,p⟩ := w.win t
  have l := Scales.above unit left p.win.first (w.a t) p.left.1
  have r := Scales.above ((norm_neg _).trans unit) right p.win.second (w.b t) p.right.1
  rw [inner_neg_right] at r
  exact ⟨X,p,show 0 < inner ℝ ((A i).foot X) U from by linarith only [l,v.pos t],
    show inner ℝ ((A j).foot X) U < 0 from by linarith only [r,v.pos t]⟩

end
end Voronoi.LinearSlice
