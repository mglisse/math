import Voronoi.Chords.Reserve

/-!
# Clustering both offsets within a common length scale
-/

namespace Voronoi.Chords

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse Bundle Copies
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N T X Y U V W O : R3} {a b d m r s c θ τ ε δ σ h t A B C D E H K M R : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {f g : ℕ → ℕ} {w : Finset S.label → ℝ}
variable {β : Type} [Fintype β] {π₀ : β → S.label} {name : S.label → S.label → β}

def ends (S : Sample R3 χ) (x y : S.label) := ((S.L x).p,(S.L y).p)

omit [Fintype β] in
theorem around_ends (c₀ : 0 < c) (left : ∀ x y, π₀ (name x y) = x)
    (wide : ∀ ⦃x y⦄, F x y → width S x y ≤ H) :
    Around (S:=S) F name (ends S) (20000/c*(c/10000*H)) := by
  intro x y u v e f g
  have a : dist (S.L x).p (S.L y).p ≤ H := by rw [dist_eq_norm]; exact wide e
  have b : dist (S.L u).p (S.L v).p ≤ H := by rw [dist_eq_norm]; exact wide f
  have r : 0 ≤ H := dist_nonneg.trans a
  rw [show 20000/c*(c/10000*H) = 2*H by field_simp; ring,ends,ends,Prod.dist_eq]
  rcases g.labels left with eq|eq
  · subst u
    rw [max_le_iff,dist_self]
    constructor
    · linarith only [r]
    have w := dist_triangle (S.L y).p (S.L x).p (S.L v).p
    rw [dist_comm (S.L y).p (S.L x).p] at w
    linarith only [a,b,w]
  subst v
  rw [max_le_iff,dist_self]
  constructor
  · have w := dist_triangle (S.L x).p (S.L y).p (S.L u).p
    rw [dist_comm (S.L y).p] at w
    linarith only [a,b,w]
  linarith only [r]

theorem group_ends (c₀ : 0 < c) (left : ∀ x y, π₀ (name x y) = x)
    (pack : Spatial.Packing (R3 × R3) (20000/c+1) n)
    (h : 0 < H) (wide : ∀ ⦃x y⦄, F x y → width S x y ≤ H)
    (pay : ∀ G, (∀ ⦃x y⦄, G x y → F x y) → (∃ x y, G x y) →
      Together (S:=S) G (ends S) (c/10000*H) → Price π₀ name G q) :
    Price π₀ name F (q*(2*(n*2))) :=
  boxes (by positivity) pack (around_ends (S:=S) c₀ left wide) pay

structure Cluster (S : Sample R3 χ) (F : S.label → S.label → Prop) (c H : ℝ) (O : R3) : Prop where
  pc : 0 < c
  cap : c ≤ 1
  ph : 0 < H
  top : ∀ ⦃x y⦄, F x y → width S x y ≤ H
  together : Together (S:=S) F (ends S) (c/10000*H)
  origin : ∃ x y, F x y ∧ O = (S.L x).p

namespace Cluster
variable (p : Cluster S F c H O)
include p

theorem close (e : F x y) (f : F u v) :
    ‖(S.L x).p-(S.L u).p‖ ≤ c/10000*H ∧ ‖(S.L y).p-(S.L v).p‖ ≤ c/10000*H := by
  have r := p.together e f
  rw [ends,ends,Prod.dist_eq,max_le_iff] at r
  exact ⟨by rw [← dist_eq_norm]; exact r.1,by rw [← dist_eq_norm]; exact r.2⟩

theorem site (e : F x y) : ‖(S.L x).p-O‖ ≤ c/10000*H := by
  obtain ⟨u,v,f,rfl⟩ := p.origin
  exact (p.close e f).1

theorem bound (e : F x y) :
    ‖((S.inUnits O one_pos).L x).p‖ ≤ 2*H ∧ ‖((S.inUnits O one_pos).L y).p‖ ≤ 2*H := by
  have w : ‖(S.L y).p-(S.L x).p‖ ≤ H := by rw [norm_sub_rev]; exact p.top e
  have a : ‖(S.L x).p-O‖ ≤ H := by
    linarith only [p.site e,p.ph,mul_le_mul_of_nonneg_right p.cap p.ph.le]
  exact ⟨(moved_p _ _ _).trans (by linarith only [a,p.ph]),(moved_p _ _ _).trans (by
    linarith only [a,w,norm_sub_le_norm_sub_add_norm_sub (S.L y).p (S.L x).p O])⟩

end Cluster

end
end Voronoi.Chords
