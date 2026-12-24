import Voronoi.Powers.Angles
import Voronoi.Soft.Blocks

/-!
# One spatial bound on an entire block of rows
-/

namespace Voronoi.Powers

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {a t : Finset S.label → ℝ}
open Breadth Paths
open Precision
variable {D₁ : Finset S.label → ℝ} {L₁ : Finset S.label → S.label → S.label → ℝ}
variable {b₀' : Finset S.label → ℕ} {r₀ s₀ : ℕ} {T₀ U₀ : Finset S.label}
open Stations
variable {B₀ : Stations.Data S.label} {I : Finset (Finset S.label)} {f : ℕ → ℕ}
variable {u₀ v₀ : Bool} {A₀ : Fin n → S.label → S.label → Finset S.label}
open Copies
variable {W₀ : Chords.Table S n₀} {e : Bool}
variable {β : Type} [Fintype β] {π₀ : β → S.label} {name : S.label → S.label → β}

/-- Two spare steps give room to bound the offsets of both lines,
even when the only guaranteed contact is extremely close. -/
theorem located (p : Ready S D₁ L₁ c ε η J a t B₀)
    (u : AngleTest (χ:=χ) c n f)
    (h : Chords.Schedule S F W₀ R) (local₀ : Chords.Schedule.Located S F W₀)
    (large : 201 ≤ R) (step : 20100 < ε/100000*R)
    (gap : Spaced S D₁ L₁ F W₀) (sub : ∀ ⦃x y⦄, G x y → F x y)
    (w : Fin (trials n+1+2) → Fin n₀) (inc : StrictMono w)
    (small : ∀ ⦃x y⦄, G x y → ∀ r, T ≤ ε/100000*S.d (W₀ (w r) x y))
    (near : ∀ ⦃x y⦄, G x y → ∀ r,
      ‖S.Q (W₀ (w r) x y) x‖ ≤ T ∨ ‖S.Q (W₀ (w r) x y) y‖ ≤ T) :
    Price π₀ name G (density (fee n f (levels S.n))) := by
  by_cases used : ∃ x y, G x y
  case neg => exact Price.empty fun x y g => used ⟨x,y,g⟩
  obtain ⟨x₀,y₀,g₀⟩ := used
  let L : Fin (trials n+1+2) := (0 : Fin (trials n+1+1)).succ
  let s := max T (S.d (W₀ (w L) x₀ y₀))
  let A := fun r : Fin (trials n+1) => W₀ (w r.succ.succ)
  refine Price.sparse (pinned (s:=s) p u (levels S.n) A ?_ ?_) S.rank_size
  · intro r r' lt a b a' b' h l
    exact gap (inc (Fin.succ_lt_succ_iff.mpr (Fin.succ_lt_succ_iff.mpr lt))) (sub h) (sub l)
  intro x y g r
  have v := sub g
  have hit := h.hit v (w r.succ.succ)
  have size : s ≤ ε/100000 * B₀.size (A r x y) := by
    rw [p.size]
    apply max_le (small g _)
    have j := h.step (sub g₀) v (inc (show L < r.succ.succ from
      Fin.succ_lt_succ_iff.mpr (Fin.succ_pos _)))
    have d := S.positive_d _ (h.hit (sub g₀) (w L)).mem
    have pe := div_pos p.board.setup.pe (by norm_num : (0:ℝ) < 100000)
    linarith only [mul_le_mul_of_nonneg_left j pe.le,mul_lt_mul_of_pos_right step d,d]
  have off (z) (l : z = x ∨ z = y) : ‖(S.L z).p‖ ≤ s := by
    have b := h.step v (sub g₀) (inc (show 0 < L from Fin.succ_pos _))
    exact ((S.L z).sizes (S.X _)).1.trans ((local₀ v (w 0) z l).trans
      (((mul_le_mul_of_nonneg_right large (S.positive_d _ (h.hit v (w 0)).mem).le).trans b).trans
        (le_max_right _ _)))
  rcases near g r.succ.succ with l|l
  · exact ⟨x,hit,.inl rfl,l.trans (le_max_left ..),off,size⟩
  exact ⟨y,hit,.inr rfl,l.trans (le_max_left ..),off,size⟩

def cost (V : Motion χ) (n : ℕ) (f : ℕ → ℕ) :=
  Soft.price V (fun h => density (fee n f h))

theorem slow (V : Motion χ) (n : ℕ) (p : Slow f) : Slow (cost V n f) :=
  Soft.slow V (fee_slow n p).density

def rows (V : Motion χ) (n : ℕ) := Soft.rows V (trials n+1+2)

theorem blocks (V : Motion χ) (p : Ready S D₁ L₁ c ε η J a t B₀)
    (u : AngleTest (χ:=χ) c n f)
    (large : 201 ≤ R) (step : 20100 < ε/100000*R) (enough : rows V n ≤ n₀)
    (a₀ : TwoScales.Pinned S O G (fun i _ _ => S.d i) W₀ R e)
    (gap : Spaced S D₁ L₁ G W₀) :
    Price π₀ name G (cost V n f (levels S.n)) := by
  let l : Fin (Soft.rows V (trials n+1+2)) → Fin n₀ := Chords.part enough
  have sm : StrictMono l := Chords.mono_part enough
  have h := a₀.schedule sm
  have s := a₀.located l
  have pe : 0 < ε/100000 := div_pos p.board.setup.pe (by norm_num)
  have pl : ε/100000 ≤ 1 := by
    linarith only [p.board.setup.ec,p.board.setup.cap]
  refine Soft.blocks (S:=S.inUnits O one_pos) (R:=R) (ε:=ε/100000) (W₀:=Chords.pass W₀ l)
    (F:=G) (π₀:=π₀) (name:=name) (m:=trials n+1+2) (f:=fun h => density (fee n f h))
    V h s (by linarith only [large]) pe pl step ?_
  intro H sub w sm' T small near
  refine located (π₀:=π₀) (name:=name) (G:=H) (p.shift O) u h s large step ?_
    sub w sm' small near
  intro r r' lt x y z v e h
  exact gap (sm lt) e h

end
end Voronoi.Powers
