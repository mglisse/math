import Voronoi.Paths.Shift

/-!
# The first observation on each of two incident edges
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

/-- The selected line can go back to a reserved observation. Only
the location and the transverse bound there matter. -/
structure Pinned (S : Sample R3 χ) (a w : Finset S.label → ℝ)
    (ε s : ℝ) (i : Finset S.label) (x y z : S.label) : Prop
    extends Pin S (ε/100000) s (w i) i x y z where
  previous : ∀ u, u = x ∨ u = y → ∀ j ∈ S.M, s ≤ ε/100000*w j →
    ∃ P, ‖P‖ ≤ s ∧ Height.h (S.L z).u (P-S.Q i z) = 0 ∧
      ‖(S.L u).residual P‖ ≤ ε/100000*a j*w j

namespace Plan
variable (p : Plan S K c ε η J a t w tag axis)
include p

theorem tiny (m : k ∈ S.M) (l : w k ≤ s) (h : i ∈ S.M)
    (b : s ≤ ε/100000*w i) : K*S.d k ≤ w i := by
  have pk : 0 ≤ K := by linarith only [p.pk]
  have e := (mul_le_mul_of_nonneg_left p.setup.ec pk).trans p.small
  have u := p.pos h
  linarith only [mul_le_mul_of_nonneg_left (((p.lower _ m).trans l).trans b) pk,
    mul_le_mul_of_nonneg_right e u.le,u]

theorem reserve (hit : S.Hit i x y) (first : z = x ∨ z = y)
    (near : ‖S.Q i z‖ ≤ s) (small : s ≤ (ε/100000)*w i)
    (earlier : S.Hit k x y) (low : w k ≤ s)
    (base : ∀ u, u = x ∨ u = y → ‖S.Q k u‖ ≤ s) :
    Pinned S a w ε s i x y z := by
  refine ⟨⟨hit,first,near,?_,small⟩,?_⟩
  · intro u e
    exact ((S.L u).sizes (S.X k)).1.trans (base u e)
  intro u e j mj b
  refine ⟨S.Q k z,base _ first,?_,?_⟩
  · change Height.h (S.L z).u ((S.L z).foot (S.X k)-(S.L z).foot (S.X i)) = _
    rw [map_sub,Bundle.offset,Bundle.offset,sub_self]
  rw [← Bundle.residual (S.L u) (S.X k)]
  exact p.across _ earlier.mem _ mj (p.tiny earlier.mem low mj b)
    (low.trans (b.trans (mul_le_of_le_one_left (p.pos mj).le
      ((Scales.fine p.setup).ec.trans (Scales.fine p.setup).cap)))) _
    (earlier.mem_of e) _ (earlier.mem_of first)

omit p in
theorem connect_of (pa : ∀ i ∈ S.M, 0 < a i) (pe : 0 < ε/100000) (pw : ∀ i ∈ S.M, 0 < w i) (h : Pinned S a w ε s i x y z) (l : Pinned S a w ε s j x' y' z')
    (r : u = x ∨ u = y) (r' : u = x' ∨ u = y') :
    bridge S (a i) (ε/100*w i) i z j z' u := by
  have mi := h.hit.mem
  obtain ⟨P,g,v,q⟩ := h.previous _ r _ mi h.small
  obtain ⟨P',g',v',q'⟩ := l.previous _ r' _ mi h.small
  let C : Finset (Contact S) := {(i,z),(i,u),(j,z')}
  let d := ε/100000*w i
  have b := pa _ mi
  have de : 0 < d := mul_pos pe (pw _ mi)
  have f : Span S C (a i) (2*d) (S.Q i z) P := by
    refine Span.project (show (i,z) ∈ C by simp [C]) ?_ ?_
    · linarith only [norm_sub_le P (S.Q i z),g,h.near,(show s ≤ d from h.small)]
    change ‖Height.h (S.L z).u (P-S.Q i z)‖ ≤ _
    rw [v,norm_zero]
    positivity
  have f' : Span S C (a i) (2*d) (S.Q j z') P' := by
    refine Span.project (show (j,z') ∈ C by simp [C]) ?_ ?_
    · linarith only [norm_sub_le P' (S.Q j z'),g',l.near,(show s ≤ d from h.small)]
    change ‖Height.h (S.L z').u (P'-S.Q j z')‖ ≤ _
    rw [v',norm_zero]
    positivity
  have m : Span S C (a i) (2*d) P P' := by
    refine Span.project (show (i,u) ∈ C by simp [C]) ?_ ?_
    · linarith only [norm_sub_le P' P,g,g',(show s ≤ d from h.small)]
    change ‖Height.h (S.L u).u (P'-P)‖ ≤ _
    rw [Scales.residual_sub]
    unfold d
    linarith only [q,q',norm_sub_le ((S.L u).residual P') ((S.L u).residual P)]
  refine ((f.add m).add f'.reverse).more b ?_
  unfold d at *
  linarith only [de]

theorem connect (h : Pinned S a w ε s i x y z) (l : Pinned S a w ε s j x' y' z')
    (r : u = x ∨ u = y) (r' : u = x' ∨ u = y') :
    bridge S (a i) (ε/100*w i) i z j z' u := by
  exact connect_of p.pa (Scales.fine p.setup).pe (fun _ m => p.pos m) h l r r'

end Plan

end
end Voronoi.Paths
