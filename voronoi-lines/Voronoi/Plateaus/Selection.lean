import Voronoi.Plateaus.Follow
import Voronoi.Paths.Plan

/-!
# Separation for growth restricted to earlier groups
-/

namespace Voronoi.Plateaus

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z z' x' y' : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {a t h w g : Finset S.label → ℝ}
variable {f : ℕ → ℕ} {root : Finset S.label → Finset S.label}
open Breadth Paths
variable {tag : Keys S n} {axis : Fin n → R3}

/-- The order on the groups is h. The allowed turn on a step is
measured with t at the root, which can be any prescribed length. -/
structure Selection (S : Sample R3 χ) (η δ : ℝ) (t h : Finset S.label → ℝ)
    (I : Finset (Finset S.label)) (root : Finset S.label → Finset S.label) (n : ℕ) : Prop where
  inside : I ⊆ S.M
  cost : 2*(n*δ) ≤ η
  path : ∀ i ∈ I, root i ∈ S.M ∧ Reach (Step S δ t h) (root i) n i
  outside : ∀ i ∈ I, ∀ j ∈ I, S.d (root j) < S.d (root i) →
    ¬ Step S δ t h (root i) i j

namespace Selection
variable (p : Selection S η δ t h I root n)
include p

theorem mem (m : i ∈ I) : root i ∈ S.M := (p.path _ m).1

theorem equal (m : i ∈ I) : Guard.band S i = Guard.band S (root i) := by
  rcases reached (p.path _ m).2 with e|e
  · exact congrArg (Guard.band S) e
  exact e.1

theorem smaller (m : i ∈ I) (ne : i ≠ root i) : h i < h (root i) :=
  ((reached (p.path _ m).2).resolve_left ne).2

theorem below (m : i ∈ I) : h i ≤ h (root i) := by
  by_cases e : i = root i
  · exact (congrArg h e).le
  exact (p.smaller m e).le

theorem separate (mi : i ∈ I) (mj : j ∈ I) (band : Guard.band S i = Guard.band S j)
    (gap : 2*S.d (root i) ≤ S.d (root j)) (low : h i < h (root j))
    (tiny : 2*S.d i ≤ S.d (root j)) (xi : x ∈ i) (xj : x ∈ j)
    (len : 2*D ≤ δ*S.d (root j)) (turn : 256*T ≤ δ*t (root j)) :
    D ≤ ‖S.Q i x-S.Q j x‖ ∨ T ≤ S.r i*‖normal S i x-normal S j x‖ := by
  have b := band.trans (p.equal mj)
  have f := p.mem mi
  have g := p.mem mj
  have l : S.d (root i) < S.d (root j) := by linarith only [gap,S.positive_d _ f]
  by_contra! deny
  apply p.outside _ mj _ mi l
  refine ⟨⟨p.inside mj,p.inside mi,b,tiny,x,xj,xi,?_,?_⟩,low⟩
  · linarith only [deny.1,len]
  have z := mul_le_mul_of_nonneg_right (within_band g (p.inside mi) b.symm)
    (norm_nonneg (normal S i x-normal S j x))
  linarith only [z,deny.2,turn]

end Selection

theorem select (S : Sample R3 χ) (t h : Finset S.label → ℝ) (e : 0 < η) :
    ∃ I root, S.M.card ≤ 2*I.card ∧
      Selection S η (unitCost η (levels S.n)) t h I root (levels S.n) := by
  obtain ⟨I,r,b,w,path,out⟩ := grow (Step S (unitCost η (levels S.n)) t h) S.d
    (S.size.trans_lt (levels_large _))
  refine ⟨I,r,w,b,?_,path,out⟩
  have l : 0 < (levels S.n : ℝ) := by exact_mod_cast levels_pos _
  unfold unitCost
  rw [← mul_div_assoc,← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith only [mul_pos l e]

end
end Voronoi.Plateaus
