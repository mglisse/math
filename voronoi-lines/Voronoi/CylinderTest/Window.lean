import Voronoi.CylinderTest.Stable
import Voronoi.ContactOrder.Basic

/-!
# Fixing a mark and a frame
-/

namespace Voronoi.CylinderTest

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {d n m b q : ℕ} {p : Departure.Gauge}
variable {N O : R3} {H A B ε δ : ℝ} {l₁ z₁ : Fin n → ℝ}

open Filter Exposure
open scoped Topology

/-- A window in the distance of the first normal from the pole. -/
def Window (S : Sample R3 χ) (O N : R3) (H ε A B : ℝ) (x y : S.label) :=
  ∃ i, S.Hit i x y ∧
    let θ := ‖normal S i x-N‖
    θ ∈ Set.Icc A B ∧ S.r i*θ ≤ H ∧ ‖S.Q i x-O‖ ≤ H ∧
      H*‖S.Q i y-S.Q i x‖ ≤ ε*(S.r i*θ)^2

variable {S : Sample R3 (some d)} {x y : S.label}

theorem Window.roles (v : Window S O N H ε A B x y) : S.color x ≠ S.color y := by
  obtain ⟨_,u,_⟩ := v
  exact u.ne_color

/-- The letter and mark at a given step are fixed before the
simultaneous realization. The comparisons may vary with the test. -/
theorem Window.letter (P : Departure.Net p) (axes : Fin P.m → Frame R3)
    (good : ∀ T : R3, ‖T‖ = 1 → inner ℝ N T = 0 →
      (axes (P.code T)).N = N ∧ ‖T-(axes (P.code T)).T‖ < p.ε)
    (unit : ‖N‖ = 1) (pa : 0 < A) (high : 4*B ≤ p.ε)
    (v : Window S O N H (p.ε/64) A B x y) :
    ∃ i c, S.Hit i x y ∧ ‖normal S i x-N‖ ∈ Set.Icc A B ∧
      ∀ᶠ Y in 𝓝 (start S), ∀ U, Pair Y.1 x y U (Y.2 (i,x,y,U)) →
        Cylinder.Code U Y.1 O (axes c) (2*(2*H)) x y p.ε (A/2/4) (2*(2*B)) := by
  obtain ⟨i,u,l,w,f,t⟩ := v
  have a : Cylinder.Sphere ∅ S.L O N H x y (p.ε/64) (S.X i) (S.r i)
      ‖normal S i x-N‖ :=
    ⟨S.positive_r _ u.mem,(S.s.mark _ u.mem).radius _ u.left,dist_eq_norm ..,
      w,f,t,u.tie.symm,by simp⟩
  obtain ⟨c,h⟩ := stable P axes good unit pa high a l
  refine ⟨i,c,u,l,eventually_all.mpr fun U => ?_⟩
  have g : Continuous (fun Y : Layout S => (Y.1,Y.2 (i,x,y,U))) := by fun_prop
  exact ((g.tendsto (start S)).eventually h).mono fun _ e => e U

theorem separate (pos : ∀ k, 0 < l₁ k)
    (gap : ∀ ⦃k j⦄, k < j → 32*p.K*z₁ k ≤ l₁ j)
    {W : Fin n → Finset S.label}
    (loc : ∀ k, ‖normal S (W k) x-N‖ ∈ Set.Icc (l₁ k) (z₁ k)) :
    Function.Injective W := by
  have lt : StrictMono (fun k => ‖normal S (W k) x-N‖) := by
    intro k j u
    have d := mul_le_mul_of_nonneg_right p.large ((pos k).le.trans ((loc k).1.trans (loc k).2))
    linarith only [pos k,(loc k).1,(loc k).2,gap u,(loc j).1,d]
  exact fun _ _ e => lt.injective (congrArg (fun W => ‖normal S W x-N‖) e)

end
end Voronoi.CylinderTest
