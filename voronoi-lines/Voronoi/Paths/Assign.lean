import Voronoi.Paths.Follow

/-!
# Assigning an effective diameter and separating repeated observations
-/

namespace Voronoi.Paths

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
variable {tag : Keys S n} {axis : Fin n → R3}
variable {C₀ : Finset (Finset S.label × S.label)} {p₀ p₁ p₂ : Finset S.label × S.label}
variable {root : Finset S.label → Finset S.label}

structure Assignment (S : Sample R3 χ) (I : Finset (Finset S.label))
    (root : Finset S.label → Finset S.label) (K η δ : ℝ) (t : Finset S.label → ℝ)
    (n : ℕ) : Prop where
  sub : I ⊆ S.M
  cost : 2*(n*δ) ≤ η
  path : ∀ i ∈ I, root i ∈ S.M ∧ Reach (Link S K δ t) (root i) n i
  outside : ∀ i ∈ I, ∀ j ∈ I,
    S.d (root j) < S.d (root i) → ¬Link S K δ t (root i) i j

theorem assign (S : Sample R3 χ) (K η : ℝ) (t : Finset S.label → ℝ)
    (ph : 0 < η) :
    ∃ I root, S.M.card ≤ 2*I.card ∧
      Assignment S I root K η (unitCost η (levels S.n)) t (levels S.n) := by
  obtain ⟨I,r,h,w,path,out⟩ := grow (Link S K (unitCost η (levels S.n)) t) S.d
    (S.size.trans_lt (levels_large _))
  refine ⟨I,r,w,h,?_,path,out⟩
  have l : 0 < (levels S.n : ℝ) := by exact_mod_cast levels_pos _
  unfold unitCost
  rw [← mul_div_assoc,← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith only [mul_pos l ph]

namespace Assignment
variable (h : Assignment S I root K η δ t n)
include h

theorem mem (m : i ∈ I) : root i ∈ S.M := (h.path _ m).1

theorem equal (m : i ∈ I) : Guard.band S i = Guard.band S (root i) := by
  rcases reached (h.path _ m).2 with e|e
  · exact congrArg (Guard.band S) e
  exact e.1

theorem lower (pk : 2 ≤ K) (m : i ∈ I) : S.d i ≤ S.d (root i) := by
  rcases reached (h.path _ m).2 with e|e
  · exact congrArg S.d e |>.le
  have d := S.positive_d _ (h.sub m)
  linarith only [e.2,mul_le_mul_of_nonneg_right pk d.le,d]

theorem kind (p : Room S K c ε η J δ a t) (m : i ∈ I) :
    S.d i = S.d (root i) ∨ S.d i ≤ η/100000*S.d (root i) := by
  rcases reached (h.path _ m).2 with e|e
  · exact .inl (congrArg S.d e)
  right
  linarith only [(p.tiny (h.sub m) (h.mem m) e.2).1,
    mul_le_mul_of_nonneg_right p.smallCost (S.positive_d _ (h.mem m)).le,S.positive_d _ (h.sub m)]

/-- Separation for any proposed length and pressure that would be
affordable as another step out of the larger group. -/
theorem apart_of (pk₀ : 2 ≤ K) (mi : i ∈ I) (mj : j ∈ I)
    (band : Guard.band S i = Guard.band S j) (gap : K*S.d (root i) ≤ S.d (root j))
    (length : 2*A ≤ δ*S.d (root j)) (time : 256*B ≤ δ*t (root j))
    (xi : x ∈ i) (xj : x ∈ j) :
    A ≤ ‖S.Q i x-S.Q j x‖ ∨
    B ≤ S.r i*‖normal S i x-normal S j x‖ := by
  have b := band.trans (h.equal mj)
  have f := h.mem mi
  have g := h.mem mj
  have d := S.positive_d _ f
  have l : S.d (root i) < S.d (root j) := by
    linarith only [gap,d,mul_le_mul_of_nonneg_right pk₀ d.le]
  by_contra! deny
  apply h.outside _ mj _ mi l
  have pk : 0 ≤ K := by linarith only [pk₀]
  refine ⟨h.sub mj,h.sub mi,b,
    (mul_le_mul_of_nonneg_left (h.lower pk₀ mi) pk).trans gap,x,xj,xi,?_,?_⟩
  · linarith only [deny.1,length]
  have z := mul_le_mul_of_nonneg_right (within_band g (h.sub mi) b.symm)
    (norm_nonneg (normal S i x-normal S j x))
  linarith only [z,deny.2,time]

theorem apart (p : Room S K c ε η J δ a t) (mi : i ∈ I) (mj : j ∈ I)
    (band : Guard.band S i = Guard.band S j) (gap : K*S.d (root i) ≤ S.d (root j))
    (xi : x ∈ i) (xj : x ∈ j) :
    J*S.d (root i) ≤ ‖S.Q i x-S.Q j x‖ ∨
    J*(t (root i)/2) ≤ S.r i*‖normal S i x-normal S j x‖ := by
  apply h.apart_of p.pk mi mj band gap _ _ xi xj
  · linarith only [p.length _ (h.mem mi) _ (h.mem mj) gap,
      mul_pos p.setup.jp (S.positive_d _ (h.mem mi))]
  linarith only [p.time _ (h.mem mi) _ (h.mem mj) gap,mul_pos p.setup.jp (p.pt _ (h.mem mi))]

end Assignment

end
end Voronoi.Paths
