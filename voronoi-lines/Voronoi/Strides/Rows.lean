import Voronoi.Strides.Change
import Voronoi.Stations.Angular

/-!
# Repeated pairs with contacts in one ball at the pressure scale
-/

namespace Voronoi.Strides

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {a t : Finset S.label → ℝ}
open Breadth Paths
open ContactOrder hiding value
open Stations
variable {b : Frame R3} {e e' : Bool} {B₁ B₂ : Site R3} {D₀ : R3} {α β γ : ℝ}

/-- The assumption on contact distances along a single line is needed
only for repetitions of the very same pair. -/
structure Repeat (S : Sample R3 χ) (t : Finset S.label → ℝ) (i j : Finset S.label) (x y : S.label) : Prop where
  rise : S.r i ≤ 2*S.r j
  turn₁ : Large (S.r i) (S.r j) (t i) ‖normal S i x-normal S j x‖
  turn₂ : Large (S.r i) (S.r j) (t i) ‖normal S i y-normal S j y‖
  left : 10*‖S.Q j x-S.Q i x‖ ≤ S.d i
  right : 10*‖S.Q j y-S.Q i y‖ ≤ S.d i

/-- Conditions for an ordered family of observations. All lengths are
measured from the origin of the test graph. -/
structure Rows (S : Sample R3 χ) (s ε : ℝ) (t : Finset S.label → ℝ)
    (F : S.label → S.label → Prop)
    (A₀ : Fin n → S.label → S.label → Finset S.label) : Prop where
  sides : ∃ side : S.label → Prop, ∀ ⦃x y⦄, F x y → side x ∧ ¬side y
  hit : ∀ r ⦃x y⦄, F x y → S.Hit (A₀ r x y) x y
  ball : ∀ r ⦃x y⦄, F x y → ‖S.Q (A₀ r x y) x‖ ≤ s ∧ ‖S.Q (A₀ r x y) y‖ ≤ s
  small : ∀ r ⦃x y⦄, F x y → s ≤ ε*t (A₀ r x y)
  jump : ∀ ⦃r r'⦄, r < r' → ∀ ⦃x y⦄, F x y → Repeat S t (A₀ r x y) (A₀ r' x y) x y
  gap : ∀ ⦃r r'⦄, r < r' → ∀ ⦃x y u v⦄, F x y → F u v →
    10^20*t (A₀ r x y)*(max (S.d (A₀ r x y)) (20*s))^2 ≤
      t (A₀ r' u v)*S.d (A₀ r x y)^2

variable {A₀ : Fin n → S.label → S.label → Finset S.label}

namespace Rows

variable (q : Rows S s ε t F A₀)
include q

theorem pin (j : Fin n) (h : F x y) :
    Pin S ε s (t (A₀ j x y)) (A₀ j x y) x y x := by
  obtain ⟨l,r⟩ := q.ball j h
  refine ⟨q.hit j h,.inl rfl,l,?_,q.small j h⟩
  rintro z (rfl|rfl)
  · exact ((S.L _).sizes _).1.trans l
  exact ((S.L _).sizes _).1.trans r

theorem chord (p : Setup c ε η J) (g : Measurements S a t) (j j' : Fin n)
    (h : F x y) (v : F u z) : 100000*‖S.Q (A₀ j' u z) z-S.Q (A₀ j' u z) u‖ ≤ t (A₀ j x y) := by
  have l := q.small j h
  have e := g.pt _ (q.hit j h).mem
  have f : 1000000*ε ≤ 1 := by linarith only [p.small,p.cube,p.sq,p.cap]
  have w := q.ball j' v
  linarith only [norm_sub_le (S.Q (A₀ j' u z) z) (S.Q (A₀ j' u z) u),
    w.1,w.2,mul_le_mul_of_nonneg_right f e.le,l,e]

theorem same {r r' : Fin n} (l : r < r') (h : F x y) :
    S.r (A₀ r x y) ≤ 2*S.r (A₀ r' x y) := (q.jump l h).rise

theorem stay {r r' : Fin n} (h : F x y) (v : F z y) :
    10*‖S.Q (A₀ r' z y) y-S.Q (A₀ r x y) y‖ ≤ max (S.d (A₀ r x y)) (20*s) :=
  le_max_of_le_right (by
    linarith only [norm_sub_le (S.Q (A₀ r' z y) y) (S.Q (A₀ r x y) y),
      (q.ball r h).2,(q.ball r' v).2])

theorem select (g : ∀ ⦃x y⦄, G x y → F x y) (r : Fin m ↪o Fin n) :
    Rows S s ε t G (fun d => A₀ (r d)) := by
  obtain ⟨side,u⟩ := q.sides
  exact ⟨⟨side,fun _ _ h => u (g h)⟩, fun _ _ _ h => q.hit _ (g h),
    fun _ _ _ h => q.ball _ (g h), fun _ _ _ h => q.small _ (g h),
    fun _ _ l _ _ h => q.jump (r.strictMono l) (g h),
    fun _ _ l _ _ _ _ h v => q.gap (r.strictMono l) (g h) (g v)⟩

end Rows

end
end Voronoi.Strides
