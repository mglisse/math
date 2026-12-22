import Voronoi.Travel.Motion

/-!
# When the contacts move in opposite directions
-/

namespace Voronoi.Travel

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v : S.label}
variable {N O Z X Y U V Q W : R3} {b d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {w : Finset S.label → ℝ}
variable {f : ℕ → ℕ}
variable {N₀ : ℕ}
variable {z z' : S.label}
open Breadth
variable {t a : Finset S.label → ℝ}
variable {m l₀' : ℕ}
variable {signs : Bool → Bool} {V₀ W₀ : R3} {B₀ : ℕ}
open Synchrony
variable {e e' : Edges F} {b₁ b₂ : Bool} {r₀ : Ribbon.Rows S F n}

theorem projected_le (h : ‖U‖ = 1) (b : Bool) (X Y : R3) :
    read U b X-read U b Y ≤ ‖X-Y‖ :=
  (le_abs_self _).trans ((Real.dist_eq ..).symm.trans_le (projected h b X Y))

theorem Lead.far (h : Lead U b₁ d X Y) (u : ‖U‖ = 1) : 9000*d ≤ ‖Y-X‖ := by
  linarith only [h.move,projected_le u b₁ Y X]

namespace Steps
variable (p : Steps S F n U signs) (opp : signs true ≠ signs false)
include p opp

theorem internal {i j : Fin n} (lt : i < j) (e f : Edges F) (a b : Bool) :
    ‖p.loc j f b-p.loc i e a‖ ≤ 8*p.diam j f := by
  have t := p.ahead lt e f a b
  have u := (p.ahead lt e f a (!b)).move
  have other : signs (!b) = !(signs b) := by
    cases b <;> cases ht : signs true <;> cases hf : signs false <;>
      simp_all only [Bool.not_true,Bool.not_false]
  rw [other,read_flip,read_flip] at u
  have h := (projected_le p.unit (signs b) (p.loc j f b) (p.loc j f (!b))).trans
    (p.range j f b (!b))
  change -read U (signs b) (p.loc i e a) + 9000*p.diam i e ≤
    -read U (signs b) (p.loc j f (!b)) at u
  have t₁ := t.dist
  change ‖p.loc j f b-p.loc i e a‖ ≤ 8*(read U (signs b) (p.loc j f b)-read U (signs b) (p.loc i e a)) at t₁
  refine t₁.trans ?_
  linarith only [u,h,p.pos i e]

theorem opposite (V : Motion χ) (q : ℕ) (e₀ : Edges F) (size : V.need < n) :
    Sparse univ F q (V.price V.need (levels S.n)) := by
  let z (i : Fin V.need) : Fin n := ⟨i.val+1,by omega⟩
  let start : Fin n := ⟨0,by omega⟩
  refine p.gaps V q (p.loc start e₀ false) z e₀ ?_
  intro i j lt e f a b
  have h : start < z i := Fin.mk_lt_mk.mpr (by omega)
  have g : z i < z j := Fin.mk_lt_mk.mpr (by omega)
  have l := (p.ahead g e f a b).far p.unit
  have c := norm_sub_le_norm_sub_add_norm_sub (p.loc (z j) f b)
    (p.loc start e₀ false) (p.loc (z i) e a)
  rw [norm_sub_rev (p.loc start e₀ false)] at c
  linarith only [p.internal opp h e₀ e false a,l,c,p.pos (z i) e]

end Steps

end
end Voronoi.Travel
