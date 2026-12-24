import Voronoi.Soft.Supply
import Voronoi.Ribbon.Blocks

/-!
# One spatial bound for an entire group of separated diameters
-/

namespace Voronoi.Soft

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {a t : Finset S.label → ℝ}
open Breadth Paths Copies SpatialTree
open Chords
variable {β : Type} [Fintype β] {π₀ : β → S.label} {name : S.label → S.label → β}
variable {W₀ : Chords.Table S n}

def rows (V : Motion χ) (m : ℕ) := V.need*(m+1+1)+1

def price (V : Motion χ) (f : ℕ → ℕ) (h : ℕ) :=
  density (V.price V.need h)+f h*(2*V.need)

theorem slow (V : Motion χ) {f : ℕ → ℕ} (p : Slow f) : Slow (price V f) :=
  (V.slow _).density.add (p.mul (Slow.const _))

/-- In a block with many returns, one and the same absolute threshold
works across all selected rows. Extra rows at the two ends of the
block supply the lower and upper diameter bounds. -/
theorem blocks (V : Motion χ) {W₀ : Chords.Table S (rows V m)} {f : ℕ → ℕ}
    (p : Schedule S F W₀ R) (a : Schedule.Located S F W₀)
    (pr : 1 ≤ R) (pe : 0 < ε) (le : ε ≤ 1) (step : 20100 < ε*R)
    (pay : ∀ (G : S.label → S.label → Prop), (∀ ⦃x y⦄, G x y → F x y) →
      ∀ (w : Fin m → Fin (rows V m)), StrictMono w → ∀ T : ℝ,
      (∀ ⦃x y⦄, G x y → ∀ t, T ≤ ε*S.d (W₀ (w t) x y)) →
      (∀ ⦃x y⦄, G x y → ∀ t,
        ‖S.Q (W₀ (w t) x y) x‖ ≤ T ∨ ‖S.Q (W₀ (w t) x y) y‖ ≤ T) →
      Price π₀ name G (f (levels S.n))) :
    Price π₀ name F (price V f (levels S.n)) := by
  by_cases used : ∃ x y, F x y
  case neg => exact Price.empty fun x y g => used ⟨x,y,g⟩
  obtain ⟨u,v,b⟩ := used
  let r := Ribbon.index V.need (m+1)
  let w := fun i (t : Fin m) => r i t.succ.castSucc
  have sm (i) : StrictMono (w i) := fun _ _ h => Ribbon.same i (by simpa only [Fin.castSucc_lt_castSucc_iff,Fin.succ_lt_succ_iff] using h)
  let D := fun j => S.d (W₀ j u v)
  have pd (j) : 0 < D j := S.positive_d _ (p.hit b j).mem
  have high {x y} (e : F x y) {i j} (lt : i < j) : S.d (W₀ i x y) ≤ D j :=
    (le_mul_of_one_le_left (S.positive_d _ (p.hit e i).mem).le pr).trans (p.step e b lt)
  have low {x y} (e : F x y) {i j} (lt : i < j) : D i ≤ S.d (W₀ j x y) :=
    (le_mul_of_one_le_left (pd i).le pr).trans (p.step b e lt)
  let lo := fun i => ε*D (r i 0)
  let hi := fun i => 201*D (r i (Fin.last (m+1)))
  let G := fun i x y => F x y ∧ ∀ t,
    ‖S.Q (W₀ (w i t) x y) x‖ ≤ lo i ∨ ‖S.Q (W₀ (w i t) x y) y‖ ≤ lo i
  have stay : Price π₀ name (fun x y => ∃ i, G i x y) (f (levels S.n)*(2*V.need)) := by
    refine Price.finite G (by simp) (fun _ _ h => h) ?_
    intro i
    refine pay _ (fun _ _ h => h.1) _ (sm i) (lo i) ?_ (fun _ _ h => h.2)
    intro x y g t
    exact mul_le_mul_of_nonneg_left (low g.1 (Ribbon.same i (by simp [Fin.lt_def]))) pe.le
  let L := LiftedSlice.Moves S lo hi
  have moving : Price π₀ name L (density (V.price V.need (levels S.n))) := by
    refine Price.sparse (V.cover _ le_rfl (fun i => (mul_pos pe (pd _)).le)
      ?_ ?_ (fun _ _ h => h)) S.rank_size
    · intro i
      have z : D (r i 0) ≤ D (r i (Fin.last (m+1))) := high b (Ribbon.same i (by simp [Fin.lt_def]))
      unfold hi
      linarith only [z,pd (r i 0),mul_le_mul_of_nonneg_right le (pd (r i 0)).le]
    intro i j h
    have z : R*D (r i (Fin.last (m+1))) ≤ D (r j 0) := p.step b b (Ribbon.later h _ _)
    unfold hi
    linarith only [mul_lt_mul_of_pos_right step (pd (r i (Fin.last (m+1)))),
      mul_le_mul_of_nonneg_left z pe.le]
  refine (moving.union stay).mono ?_
  intro x y g
  by_cases e : ∃ i, G i x y
  · exact Or.inr e
  left
  intro i
  have z : ¬ ∀ t, ‖S.Q (W₀ (w i t) x y) x‖ ≤ lo i ∨
      ‖S.Q (W₀ (w i t) x y) y‖ ≤ lo i := fun h => e ⟨i,g,h⟩
  push Not at z
  obtain ⟨t,h,k⟩ := z
  refine ⟨_,p.hit g (w i t),fun q hq => ⟨?_,(a g _ q hq).trans
    (mul_le_mul_of_nonneg_left (high g (Ribbon.same i (by simp [Fin.lt_def]))) (by norm_num))⟩⟩
  rcases hq with rfl|rfl
  · exact h.le
  exact k.le

end
end Voronoi.Soft
