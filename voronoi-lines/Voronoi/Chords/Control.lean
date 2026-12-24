import Voronoi.Chords.Bands

/-!
# Uniform bounds shared by the two regular cases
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

/-- Constants chosen before looking at any graph. -/
structure Control (c B A K R : ℝ) : Prop extends Sizes c B A where
  slope_fit : 400000000 ≤ c^2*K
  vol_fit : 50000000000000000*B ≤ c^5*K
  wide : 10000000000000000000000000000000000000000*A ≤ c^10*R

namespace Control
variable (p : Control c B A K R)
include p

theorem pk : 0 < K := pos_of_mul_pos_right (lt_of_lt_of_le
  (by norm_num : (0:ℝ) < 400000000) p.slope_fit) (sq_nonneg _)

theorem jr : 100000*A ≤ c^3*R ∧ 100000000000000000000 ≤ c^5*R := by
  have r := pos_of_mul_pos_right (lt_of_lt_of_le (mul_pos (by norm_num) p.pa) p.wide)
    (pow_pos p.pc 10).le
  have h (n : ℕ) (k : n ≤ 10) : c^10*R ≤ c^n*R :=
    mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one p.pc.le p.cap k) r.le
  constructor
  · linarith only [p.wide,h 3 (by decide),p.pa]
  linarith only [p.wide,h 5 (by decide),p.ample]

theorem jump (d : 0 < a) (l : R*a ≤ b) : Jump c a b := by
  unfold Jump
  linarith only [mul_le_mul_of_nonneg_right p.jr.1 d.le,mul_le_mul_of_nonneg_left l
    (pow_pos p.pc 3).le,mul_le_mul_of_nonneg_right p.ample d.le,d]

theorem big_step (d : 0 < a) (l : R*a ≤ b) :
    10000000000000000000000000000000000000000*A*a ≤ c^10*b := by
  linarith only [mul_le_mul_of_nonneg_right p.wide d.le,
    mul_le_mul_of_nonneg_left l (pow_pos p.pc 10).le]

end Control

/-- A row has ordinary partners, a usable transverse direction, or
an estimate on the entire turn for every later diameter. -/
def Alternatives (S : Sample R3 χ) (c B : ℝ) (i : Finset S.label) (x y : S.label)
    (I : Fin n → Finset S.label) :=
  (∀ z ∈ i, x ≠ z → Partner S c i x z) ∨
    (∃ U H, ArmTest S i x U H ∧ (∀ t, Across S i (I t) U H) ∧
      B*slope S x y*S.d i ≤ H ∧ B*width S x y ≤ H) ∨
    ∃ H, 0 < H ∧ H ≤ 202*S.d i ∧ (∀ t, Direct S i (I t) H) ∧
      B*slope S x y*S.d i ≤ H ∧ B*width S x y ≤ H

theorem Alternatives.take {I : Fin n → Finset S.label} (a : Alternatives S c B i x y I)
    (f : Fin q → Fin n) : Alternatives S c B i x y (fun t => I (f t)) := by
  rcases a with h|⟨U,H,l,r,u⟩|⟨H,l,b,r,u⟩
  · exact .inl h
  · exact .inr (.inl ⟨U,H,l,fun t => r (f t),u⟩)
  exact .inr (.inr ⟨H,l,b,fun t => r (f t),u⟩)

/-- All offset bounds also hold against the diameter on each other edge. -/
structure Block (S : Sample R3 χ) (F : S.label → S.label → Prop) (W₀ : Table S n)
    (c δ B A K R : ℝ) : Prop extends Run S F W₀ c δ R where
  bound : Control c B A K R
  capδ : δ ≤ 1
  tiny : ∀ ⦃x y⦄, F x y → ∀ t, Tiny S c (W₀ t x y) x
  partners : ∀ ⦃x y⦄, F x y → ∀ t, Alternatives S c B (W₀ t x y) x y (fun s => W₀ s x y)
  trim : ∀ ⦃x y⦄, F x y → 20*B*slope S x y ≤ c
  off : ∀ ⦃x y u v⦄, F x y → F u v → ∀ t,
    ‖(S.L x).p‖ ≤ S.d (W₀ t u v) ∧ ‖(S.L y).p‖ ≤ S.d (W₀ t u v)
  small : ∀ ⦃x y u v⦄, F x y → F u v → ∀ t,
    1000000000000000*width S x y ≤ c^3*S.d (W₀ t u v) ∧ 20*B*width S x y ≤ c*S.d (W₀ t u v)

variable {W₀ : Table S n} {t₁ t₂ t₃ : Fin n}

namespace Block
variable (p : Block S F W₀ c δ B A K R)
include p

theorem take (e : ∀ ⦃x y⦄, G x y → F x y) {r : Fin q → Fin n} (j : StrictMono r) :
    Block S G (pass W₀ r) c δ B A K R :=
  ⟨p.toRun.take e j,p.bound,p.capδ,fun _ _ h t => p.tiny (e h) (r t),
    fun _ _ h t => (p.partners (e h) (r t)).take r,fun _ _ h => p.trim (e h),
    fun _ _ _ _ h k t => p.off (e h) (e k) (r t),
    fun _ _ _ _ h k t => p.small (e h) (e k) (r t)⟩

theorem sub (e : ∀ ⦃x y⦄, G x y → F x y) : Block S G W₀ c δ B A K R := p.take e strictMono_id

theorem jump (e : F x y) (f : F u v) (l : t₁ < t₂) :
    Jump c (S.d (W₀ t₁ x y)) (S.d (W₀ t₂ u v)) :=
  p.bound.jump (p.mixed e t₁).pd (p.grow e f l)

theorem thin (e : F x y) (t : Fin n) : width S x y ≤ c^2*S.d (W₀ t x y) := by
  have m := p.mixed e t
  linarith only [(p.small e e t).1,m.pw,mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one m.pc.le m.cap (by decide : 2 ≤ 3)) m.pd.le]

end Block

end
end Voronoi.Chords
