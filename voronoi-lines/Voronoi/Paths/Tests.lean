import Voronoi.Paths.Reserve

/-!
# The two applications of the angular graph test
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
variable {x' y' : S.label}

structure Inside (S : Sample R3 χ) (w : Finset S.label → ℝ)
    (ε s : ℝ) (i : Finset S.label) (x y z : S.label) : Prop
    extends Pin S (ε/100000) s (w i) i x y z where
  short : S.d i ≤ ε/100000*w i
  both : ∀ u, u = x ∨ u = y → ‖S.Q i u‖ ≤ s

namespace Plan
variable (p : Plan S K c ε η J a t w tag axis)
include p

theorem compare (h : Pinned S a w ε s i x y z) (l : Pinned S a w ε s j x' y' z')
    (r : u = x ∨ u = y) (r' : u = x' ∨ u = y') (eq : tag i z = tag j z') :
    Scales.Tests S J c t i z j z' (axis (tag i z)) := by
  rcases p.respond _ h.hit.mem _ h.mem with h'|h'
  case inr =>
    refine h' _ l.hit.mem _ l.mem _ (h.hit.mem_of r) (l.hit.mem_of r') eq ?_
    linarith only [norm_sub_le (S.Q j z') (S.Q i z),h.near,l.near,h.small]
  intro g
  refine h' _ l.hit.mem _ l.mem _ (h.hit.mem_of r)
    (p.connect h l r r') g _ ?_
  rw [sub_self,norm_zero,mul_zero]
  exact mul_nonneg p.setup.pe.le (mul_nonneg (by norm_num) (p.pt _ h.hit.mem).le)

theorem outer_rules (s : ℝ) :
    Scales.Rules S c ε η J t w tag axis s (Pinned S a w ε s)
      (fun i j => K*w i ≤ w j) := by
  refine ⟨p.toCriteria,p.unit,fun _ _ _ _ h => h.toPin,?_⟩
  intro i j x y z x' y' z' u k h l r r' b v gap
  have f := p.compare h l r r' (b.trans v.symm)
  have g := p.compare l h r' r (v.trans b.symm)
  rw [b] at f
  rw [v] at g
  refine ⟨p.toCriteria.ordered h.hit.mem l.hit.mem (.inr (p.scale _ h.hit.mem _ l.hit.mem gap))
    f g,?_⟩
  rintro rfl e
  exact p.apart _ h.hit.mem _ l.hit.mem e gap _ h.mem l.mem

theorem inner_bridge (h : Inside S w ε s i x y z) (l : Inside S w ε s j x' y' z')
    (r : u = x ∨ u = y) (r' : u = x' ∨ u = y') :
    bridge S (a i) (ε/100*w i) i z j u u := by
  refine Span.project (show (i,u) ∈ ({(i,z),(i,u),(j,u)} : Finset (Contact S)) by simp) ?_ ?_
  · linarith only [norm_sub_le (S.Q j u) (S.Q i z),l.both _ r',h.near,h.small,
      mul_pos p.setup.pe (p.pos h.hit.mem)]
  have m := h.hit.mem
  have pk : 0 ≤ K := by linarith only [p.pk]
  have e := (mul_le_mul_of_nonneg_left p.setup.ec pk).trans p.small
  have d := p.pos m
  have low : K*S.d i ≤ w i := by
    linarith only [mul_le_mul_of_nonneg_left h.short pk,mul_le_mul_of_nonneg_right e d.le,d]
  change ‖Height.h (S.L u).u (S.Q j u-S.Q i z)‖ ≤ _
  rw [← neg_sub (S.Q i z),map_neg,norm_neg]
  change ‖Height.h (S.L u).u (S.Q i z-(S.L u).foot (S.X j))‖ ≤ _
  rw [Bundle.residual,← Bundle.residual (S.L u) (S.X i)]
  refine (p.across _ m _ m low le_rfl _ (h.hit.mem_of r) _ h.mem).trans ?_
  linarith only [mul_pos (mul_pos p.setup.pe (p.pa _ m)) d]

theorem inner_rules (s : ℝ) :
    Scales.Rules S c ε η J t w tag axis s (Inside S w ε s)
      (fun i j => Guard.band S i < Guard.band S j) := by
  refine ⟨p.toCriteria,p.unit,fun _ _ _ _ h => h.toPin,?_⟩
  intro i j x y z x' y' z' u k h l r r' b v gap
  have m := h.hit.mem
  have n := l.hit.mem
  refine ⟨⟨gap.le,fun e => (gap.ne e).elim,?_⟩,fun _ e => (gap.ne e).elim⟩
  intro _
  have g := p.bands _ m _ n gap
  rw [← b]
  rcases p.respond _ m _ h.mem with h'|h'
  case inr =>
    refine h' _ n _ l.mem _ (h.hit.mem_of r) (l.hit.mem_of r') (b.trans v.symm) ?_ (.inl g)
    linarith only [norm_sub_le (S.Q j z') (S.Q i z),h.near,l.near,h.small]
  refine h' _ n _ (l.hit.mem_of r') _ (h.hit.mem_of r)
    (p.inner_bridge h l r r') (.inl g) _ ?_
  have e : S.r i ≤ S.r j := by
    linarith only [g,mul_le_mul_of_nonneg_right p.setup.high (S.positive_r _ m).le,
      S.positive_r _ m]
  refine (mul_le_mul_of_nonneg_right e (norm_nonneg _)).trans ?_
  rw [same_station n]
  linarith only [norm_sub_le (S.Q j z') (S.Q j u),l.both _ r',l.near,h.small,
    mul_le_mul_of_nonneg_left (p.strong _ m) p.setup.pe.le,mul_pos p.setup.pe (p.pos m)]

end Plan

end
end Voronoi.Paths
