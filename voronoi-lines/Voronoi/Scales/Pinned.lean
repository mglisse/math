import Voronoi.Scales.Middle

/-!
# Small contacts on incident edges
-/

namespace Voronoi.Scales

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v : S.label}
variable {N O Z T X Y U V Q W : R3} {b d r s c θ τ ε δ σ h A B C D E H K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {w : Finset S.label → ℝ}
variable {f : ℕ → ℕ}
variable {N₀ : ℕ}
variable {z z' : S.label}
open Breadth
variable {a : ℝ → ℝ} {t : Finset S.label → ℝ} {A₀ : Finset R3} {g : Frame K A₀}
variable {m l₀' : ℕ}
variable {tag : Keys S n} {axis : Fin n → R3}

/-- In addition to the angular test's hypotheses, both lines of the
tested edge are close to its selected contact in transverse units. -/
structure Pinned (S : Sample R3 χ) (a : ℝ → ℝ) (t w : Finset S.label → ℝ)
    (ε s : ℝ) (i : Finset S.label) (x y z : S.label) : Prop
    extends Pin S (ε/100000) s (w i) i x y z where
  across : ∀ u, u = x ∨ u = y → ∀ j ∈ S.M, s ≤ w j →
    ‖(S.L u).residual (S.Q i z)‖ ≤ 50*a (t j)*s

theorem residual_sub (L : Site R3) (X Y : R3) :
    Height.h L.u (X-Y) = L.residual X-L.residual Y := by
  rw [← Bundle.residual L X X,← Bundle.residual L X Y,← map_sub,sub_sub_sub_cancel_right]

variable {x' y' : S.label}

namespace Plan
variable (p : Plan S K c ε η J a t w tag axis)
include p

theorem compare (h : Pinned S a t w ε s i x y z) (l : Pinned S a t w ε s j x' y' z')
    (r : u = x ∨ u = y) (r' : u = x' ∨ u = y') :
    Tests S J c t i z j z' (axis (tag i z)) := by
  have mi := h.hit.mem
  have mj := l.hit.mem
  have near : ‖S.Q j z'-S.Q i z‖ ≤ 2*(ε/100000)*w i := by
    linarith only [norm_sub_le (S.Q j z') (S.Q i z),h.near,l.near,h.small]
  have low : s ≤ w i := by
    linarith only [h.small,mul_le_mul_of_nonneg_right (p.setup.ec.trans p.setup.cap)
      (p.pos mi).le,p.pos mi]
  refine p.respond _ mi _ h.mem _ mj _ l.mem u (h.hit.mem_of r) ?_ ?_
  · simpa only [p.size _ mi,diam] using near
  rw [residual_sub,show t i*a (t i) = w i from (p.size _ mi).symm]
  refine (norm_sub_le _ _).trans ?_
  linarith only [h.across _ r _ mi low,l.across _ r' _ mi low,
    mul_le_mul_of_nonneg_left h.small (p.pa mi).le]

theorem later (h : Pinned S a t w ε s i x y z) (l : Pinned S a t w ε s j x' y' z')
    (r : u = x ∨ u = y) (r' : u = x' ∨ u = y') {k : Fin n}
    (b : tag i z = k) (v : tag j z' = k)
    (gap : Guard.band S i < Guard.band S j ∨ Jump η (t i) (t j)) :
    Checked S J c η t w i z j z' (axis k) := by
  have j₁ := p.compare h l r r'
  have j₂ := p.compare l h r' r
  rw [b] at j₁
  rw [v] at j₂
  have a := p.criteria.ordered h.hit.mem l.hit.mem gap j₁ j₂
  refine ⟨a,?_⟩
  rintro rfl e
  rw [p.size _ h.hit.mem]
  exact p.apart _ h.hit.mem _ l.hit.mem e (a.jump e) _ h.mem l.mem (b.trans v.symm)

end Plan

end
end Voronoi.Scales
