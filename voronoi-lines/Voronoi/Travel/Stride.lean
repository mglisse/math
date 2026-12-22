import Voronoi.Travel.Sign

/-!
# The directional assumption used by the order of normals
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

/-- The sign may depend on the mark and one winning label. -/
def Runs (S : Sample R3 χ) (T : ℝ) (i : Finset S.label) (x : S.label) (b : Bool) :=
  ∀ j, Visit S T i j x → 1000000*S.d i ≤ orient b (step S i j x)

def Strides (S : Sample R3 χ) (T : ℝ) :=
  ∀ i ∈ S.M, ∀ x ∈ i, ∃ b, Runs S T i x b

theorem Thin.strides (p : Thin S T) : Strides S T := by
  intro i m x _
  obtain ⟨b,h⟩ := predict m x
  exact ⟨b,fun _ v => v.sign p h⟩

theorem Strides.sub (p : Strides S T) (s : I ⊆ S.M) : Strides (S.within I s) T := by
  intro i m x h
  obtain ⟨b,g⟩ := p _ (s m) _ h
  exact ⟨b,fun j v => g j ⟨s v.first,s v.last,v.a,v.b,v.far,v.close,v.span⟩⟩

theorem Strides.shift (p : Strides S T) (O : R3) : Strides (S.inUnits O one_pos) T := by
  let Y := S.inUnits O one_pos
  have r (i) : Y.r i = S.r i := div_one _
  have s (i) : Y.d i = S.d i := div_one _
  intro i m x h
  obtain ⟨b,g⟩ := p i m x h
  refine ⟨b,?_⟩
  intro j v
  have u := v.close
  have l := v.span
  have a := v.far
  rw [Guard.normal_shift,Guard.normal_shift,r] at u
  rw [Bundle.translated_foot,Bundle.translated_foot,sub_sub_sub_cancel_right] at l
  rw [r,r] at a
  have eq : step Y i j x = step S i j x := by
    have e := Travel.travel (S.inUnits O one_pos) i j x
    rw [Bundle.translated_foot,Bundle.translated_foot,sub_sub_sub_cancel_right,
      Travel.travel] at e
    have n : (S.L x).u ≠ 0 := norm_ne_zero_iff.mp (by rw [(S.L x).unit]; exact one_ne_zero)
    exact (smul_left_injective ℝ n e).symm
  rw [eq,s]
  exact g j ⟨v.first,v.last,v.a,v.b,a,u,l⟩

/-- Geometry supplies a signed displacement. The graph argument uses
only this conclusion at consecutive observations. -/
structure Advance (S : Sample R3 χ) (i j : Finset S.label) (x : S.label) (b : Bool)
    (D : ℝ := S.d i) : Prop where
  first : i ∈ S.M
  last : j ∈ S.M
  a : x ∈ i
  bmem : x ∈ j
  amount : 1000000*D ≤ orient b (step S i j x)

theorem Advance.forward {b : Bool} (g : Advance S i j x b D)
    (w : Test S V) (l : 0 < D) : read V b (S.Q i x) + 500000*D ≤ read V b (S.Q j x) := by
  have a := g.amount
  have m := mul_le_mul_of_nonneg_left (w.2 _ g.first _ g.a)
    (show 0 ≤ orient b (step S i j x) by linarith only [a,l])
  have e := congrArg (inner ℝ V) (Travel.travel S i j x)
  dsimp only at e
  rw [inner_sub_right,real_inner_smul_right] at e
  cases b <;> simp only [read,orient,Bool.false_eq_true,if_false,if_true] at m a ⊢ <;>
    linarith only [a,m,e]

end
end Voronoi.Travel
