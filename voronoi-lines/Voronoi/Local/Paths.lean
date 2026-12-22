import Voronoi.Local.Inside

/-!
# Paths staying in the cell of the root
-/

namespace Voronoi.Local

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {S : Sample R3} {i j k l : Finset S.label} {x y u z z' x' y' : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ m : ℕ} {P : Angles} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {a t h w p g : Finset S.label → ℝ}
variable {f : ℕ → ℕ} {root : Finset S.label → Finset S.label}
open Breadth Paths
variable {tag : Keys S n} {axis : Fin n → R3}
variable {b : Frame R3} {B₁ B₂ : Site R3} {D₀ : R3} {α β γ : ℝ}
variable {A₀ : Finset R3} {C₀ : Finset S.label → Finset R3} {r₀ : Finset S.label → ℕ}
variable {F₀ : Finset (Finset S.label)} {o : Finset S.label → Finset S.label}
open Stations

structure Move (S : Sample R3) (δ : ℝ) (C₀ : Finset S.label → Finset R3)
    (r₀ : Finset S.label → ℕ) (k i j : Finset S.label) : Prop
    extends Paths.Link S 2 δ S.d k i j where
  cell : C₀ j ⊆ C₀ k
  earlier : r₀ k < r₀ j

theorem reached (h : Reach (Move S δ C₀ r₀) k n i) :
    i = k ∨ Guard.band S i = Guard.band S k ∧ C₀ i ⊆ C₀ k ∧ r₀ k < r₀ i := by
  cases h with
  | start => exact .inl rfl
  | step _ e => exact .inr ⟨e.band,e.cell,e.earlier⟩

theorem follow (h : Reach (Move S δ C₀ r₀) k n i) :
    Reach (Paths.Link S 2 δ S.d) k n i := by
  induction h with
  | start => exact .start _
  | step _ e ih => exact .step ih e.toLink

structure Saved (P : Angles) (S : Sample R3) (c ε η J δ : ℝ) (a t : Finset S.label → ℝ)
    (C₀ : Finset S.label → Finset R3) (r₀ : Finset S.label → ℕ)
    (I : Finset (Finset S.label)) (root : Finset S.label → Finset S.label) (n : ℕ) : Prop
    extends Region P S c ε η J δ a t C₀ r₀ where
  inside : I ⊆ S.M
  cost : 2*(n*δ) ≤ η
  path : ∀ i ∈ I, root i ∈ S.M ∧ Reach (Move S δ C₀ r₀) (root i) n i
  outside : ∀ i ∈ I, ∀ j ∈ I, S.d (root j) < S.d (root i) →
    ¬ Move S δ C₀ r₀ (root i) i j

namespace Saved
variable (v : Saved P S c ε η J δ a t C₀ r₀ I root n)
include v

theorem mem (m : i ∈ I) : root i ∈ S.M := (v.path _ m).1

theorem equal (m : i ∈ I) : Guard.band S i = Guard.band S (root i) := by
  rcases reached (v.path _ m).2 with e|e
  · exact congrArg (Guard.band S) e
  exact e.1

theorem cell (m : i ∈ I) : C₀ i ⊆ C₀ (root i) := by
  rcases reached (v.path _ m).2 with e|e
  · exact (congrArg C₀ e).subset
  exact e.2.1

theorem higher (m : i ∈ I) (ne : i ≠ root i) : r₀ (root i) < r₀ i :=
  ((reached (v.path _ m).2).resolve_left ne).2.2

theorem weak (m : i ∈ I) : r₀ (root i) ≤ r₀ i := by
  by_cases e : i = root i
  · exact (congrArg r₀ e).ge
  exact (v.higher m e).le

theorem borrowed (mi : i ∈ I) (ne : i ≠ root i) : stepsize S t J δ i (root i) :=
  v.between (v.inside mi) (v.mem mi) (v.cell mi) (v.higher mi ne)

end Saved

theorem save (v : Region P S c ε η J (unitCost η (levels S.n)) a t C₀ r₀) :
    ∃ I root, S.M.card ≤ 2*I.card ∧
      Saved P S c ε η J (unitCost η (levels S.n)) a t C₀ r₀ I root (levels S.n) := by
  obtain ⟨I,r,b,w,path,out⟩ := grow (Move S (unitCost η (levels S.n)) C₀ r₀) S.d
    (S.size.trans_lt (levels_large _))
  refine ⟨I,r,w,v,b,?_,path,out⟩
  have e := v.setup.ph
  have l : 0 < (levels S.n : ℝ) := by exact_mod_cast levels_pos _
  unfold unitCost
  rw [← mul_div_assoc,← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith only [mul_pos l e]

end
end Voronoi.Local
