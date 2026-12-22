import Voronoi.Bundle.Steps

/-!
# Choosing between two moving feet and a mixed pair
-/

namespace Voronoi.Bundle

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v : S.label}
variable {N T X Y U V : R3} {a b d m r s c θ τ ε δ σ h A B C D E H K M R : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {f g : ℕ → ℕ} {w : Finset S.label → ℝ}

variable {α : Type}
variable {A₀ : Series S w (n+2) K}

/-- The two middle-step alternatives. A mark of the second kind can
be used in the angular test after fixing its code. -/
def moved (S : Sample R3 χ) (w : Finset S.label → ℝ) (c : ℝ)
    (i : Finset S.label) (x y : S.label) :=
  S.Hit i x y ∧ LiftedSlice.Band S i x y (c^2/10*w i) (201*w i)

abbrev Choice (S : Sample R3 χ) (α : Type) :=
  α → Finset S.label → S.label → S.label → Prop

structure Rule (P : Angles χ) (A₀ : Series S w (n+2) K)
    (c R : ℝ) (L : Choice S α) (J : S.label → S.label → Prop) : Prop where
  pc : 0 < c
  cap : c ≤ 1
  pr : 1 ≤ R
  high : 100*201 ≤ c^2/10*K
  jump : R ≤ c*K
  pos : ∀ i ∈ S.M, 0 < w i
  width : ∀ i ∈ S.M, S.d i ≤ w i
  pass : ∀ t, ∀ ⦃x y⦄, J x y → ∃ i ∈ A₀.part (innerStep t),
    moved S w c i x y ∨ (∃ z, L z i x y) ∨ ∃ z, L z i y x
  lower : ∀ z i x y, L z i x y → c*w i ≤ S.d i
  near : ∀ z i x y, L z i x y → ∀ j u v, L z j u v →
    ‖view S i-view S j‖ ≤ (P.atQ 0).δ/2
  test : ∀ q {G : S.label → S.label → Prop}
    (Z : Steps S G (P.atQ 0).δ R (P.atQ 0).b) (z : α),
    (∀ t e, L z (Z.row t e) e.val.1 e.val.2) →
    Sparse univ G q (P.labels (levels S.n))

namespace Rule
variable {L : Choice S α} {J : S.label → S.label → Prop} (d₀ : Rule P A₀ c R L J)
include d₀

theorem motion (V : Motion χ) (t : Fin V.need → Fin (n+2)) (mono : StrictMono t)
    (g : ∀ ⦃x y⦄, F x y → ∀ u, ∃ i ∈ A₀.part (t u), moved S w c i x y) :
    Sparse univ F q (V.price V.need (levels S.n)) := by
  obtain ⟨a,z,h,le,sep,bands⟩ := A₀.bounds d₀.pos
  have p := d₀.pc
  have b := d₀.cap
  have pc := (by positivity : 0 < c^2/10)
  refine V.cover q (a:=fun u => c^2/10*a (t u)) (z:=fun u => 201*z (t u)) le_rfl
    (fun u => (mul_pos pc (h _)).le) ?_ ?_ ?_
  · intro u
    linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ p.le b 2)
      (h (t u)).le,h (t u),le (t u)]
  · intro u v lt
    linarith only [mul_lt_mul_of_pos_left (sep (mono lt)) pc,
      mul_le_mul_of_nonneg_right d₀.high ((h (t u)).trans_le (le _)).le]
  intro x y g₀ u
  obtain ⟨i,m,e,j⟩ := g g₀ u
  refine ⟨i,e,?_⟩
  intro k hk
  obtain ⟨v₀,v₁⟩ := j k hk
  have bd := bands (t u) i m
  exact ⟨(mul_le_mul_of_nonneg_left bd.1 pc.le).trans v₀,
    v₁.trans (mul_le_mul_of_nonneg_left bd.2 (by norm_num))⟩

theorem trial (z : α) (t : Fin ((P.atQ 0).b+2) → Fin (n+2)) (mono : StrictMono t)
    (g : ∀ ⦃x y⦄, F x y → ∀ u, ∃ i ∈ A₀.part (t u), L z i x y) :
    Sparse univ F q (P.labels (levels S.n)) := by
  choose i m p using fun a (e : Edges S F) => g e.property a
  refine d₀.test q ⟨i,fun a b e f => d₀.near _ _ _ _ (p a e) _ _ _ (p b f),?_⟩ z p
  intro a b lt e f
  have d := A₀.gaps (mono lt) _ (m a e) _ (m b f)
  refine le_trans (mul_le_mul_of_nonneg_left (d₀.width _ (A₀.sub _ (m a e)))
    (zero_le_one.trans d₀.pr)) ?_
  linarith only [mul_le_mul_of_nonneg_right d₀.jump (d₀.pos _ (A₀.sub _ (m a e))).le,
    mul_lt_mul_of_pos_left d d₀.pc,d₀.lower z _ _ _ (p b f)]

end Rule

end
end Voronoi.Bundle
