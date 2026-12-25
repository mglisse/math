import Voronoi.StationSlots.Divide

/-!
# Carrying distances along a walk of incident edges
-/

namespace Voronoi.StationSeries

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies PlaneCopies Compression ContactOrder RaySteps StationRows RadialKeys AnchorRows
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c M H R : ℝ} {i j l l' : Fin n} {t : Fin b ↪o Fin n}
variable {T : Table S Z n} {Y : Z → R3} {U N O P Q : R3} {σ : Bool → Bool}
variable {B η ε C μ δ ξ : ℝ} {I I' : Finset S.label} {r r' : S.label}
variable {P₀ : Stations.Data S.label} {τ ρ : Bool}
variable {t₀ : Fin b → Fin n} {J₀ : ℕ}
variable {w : Finset S.label → ℝ} {a₁ : Bool}

/-- The factor two in successive sizes absorbs the cost of each
change of edge. The distance error does not grow with the walk length. -/
theorem carry {r₀ : Fin n → Z → ℝ}
    (close : ∀ a, ∀ e ∈ E, ∀ z ∈ E, V a e = V a z →
      ∀ i, H*‖Y e-Y z‖ ≤ r₀ i e)
    (later : ∀ a, ∀ e ∈ E, ∀ z ∈ E, V a e = V a z →
      ∀ i j, i < j → H*r₀ i e ≤ r₀ j z)
    (g : 2 ≤ H)
    (u : Walk V E x k y) (gap : i.val+k < j.val)
    (near : H*dist P (Y x) ≤ r₀ i x) :
    2*r₀ i x ≤ r₀ j y ∧ H*dist P (Y y) ≤ r₀ j y := by
  have pos (x : Z) (m : x ∈ E) (i : Fin n) : 0 ≤ r₀ i x := by
    simpa using close false x m x m rfl i
  have high (x : Z) (m : x ∈ E) (y : Z) (l : y ∈ E) (a : Bool)
      (eq : V a x = V a y) (i j : Fin n) (lt : i < j) : 2*r₀ i x ≤ r₀ j y :=
    (mul_le_mul_of_nonneg_right g (pos _ m i)).trans (later _ _ m _ l eq _ _ lt)
  induction u generalizing j with
  | start m =>
    have r := high _ m _ m false rfl i j gap
    exact ⟨r,by linarith only [r,near,pos _ m i]⟩
  | @next k y z a t same m ih =>
    let l : Fin n := ⟨i.val+k+1,lt_trans gap j.isLt⟩
    have low : i.val+k < l.val := Nat.lt_succ_self _
    obtain ⟨u,v⟩ := ih low
    have r := high _ t.last _ m _ same l j gap
    have h := close _ _ t.last _ m same l
    rw [← dist_eq_norm] at h
    exact ⟨by linarith only [u,r,pos _ t.last l],
      by linarith only [r,v,h,mul_le_mul_of_nonneg_left (dist_triangle P (Y y) (Y z)) (by linarith only [g] : 0 ≤ H)]⟩

theorem along (p : Series T V E L w Y H) (g : 2 ≤ H)
    (u : Walk V E x k y) (gap : i.val+k < j.val)
    (near : H*dist P (Y x) ≤ w (T.X i x)) :
    2*w (T.X i x) ≤ w (T.X j y) ∧ H*dist P (Y y) ≤ w (T.X j y) :=
  carry (r₀:=fun i e => w (T.X i e)) p.close p.later g u gap near

end
end Voronoi.StationSeries
