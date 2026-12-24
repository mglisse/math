import Voronoi.Chords.Control

/-!
# From uniform separations to comparisons between two or three witnesses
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

variable {W₀ : Table S n} {t₁ t₂ t₃ : Fin n}

def Below (S : Sample R3 χ) (F : S.label → S.label → Prop) (W₀ : Table S n) (c : ℝ) :=
  ∀ ⦃x y u v⦄, F x y → F u v → ∀ t,
    Low S c x y (W₀ t u v) ∧ 2*width S x y ≤ allowance (c/400)*slope S x y*S.d (W₀ t u v)

def Above (S : Sample R3 χ) (F : S.label → S.label → Prop) (W₀ : Table S n) (c : ℝ) :=
  ∀ ⦃x y u v⦄, F x y → F u v → ∀ t, High S c x y (W₀ t u v)

def ShortLegs (S : Sample R3 χ) (c : ℝ) (F : S.label → S.label → Prop) (W₀ : Table S n)
    (bound : Fin n → S.label → S.label → ℝ) :=
  ∀ ⦃x y⦄, F x y → ∀ t z, z ∈ W₀ t x y → x ≠ z →
    Partner S c (W₀ t x y) x z ∧ arm S x z ≤ bound t x y

def lowCap (S : Sample R3 χ) (W₀ : Table S n) (B : ℝ) (t : Fin n) (x y : S.label) :=
  B*slope S x y*S.d (W₀ t x y)

def highCap (S : Sample R3 χ) (B : ℝ) (_ : Fin n) (x y : S.label) := B*width S x y

namespace Block
variable (p : Block S F W₀ c δ B A K R)
include p

theorem pair_lo (h : Below S F W₀ c) (e : F x y) (f : F u y) (l : t₁ < t₂) :
    LowPair S c (W₀ t₁ x y) (W₀ t₂ u y) x y u :=
  ⟨p.mixed e _,p.mixed f _,p.cap p.capδ e f _ _,p.jump e f l,
    (p.off e f _).1,(p.off f e _).1,(h e e _).1,(h e f _).1,(h f e _).1,(h f f _).1⟩

theorem pair_hi (h : Above S F W₀ c) (e : F x y) (l : t₁ < t₂) :
    HighPair S c (W₀ t₁ x y) (W₀ t₂ x y) x y :=
  ⟨p.mixed e _,p.mixed e _,p.cap p.capδ e e _ _,p.jump e e l,h e e _,h e e _⟩

theorem low (h : Below S F W₀ c) (s : ShortLegs S c F W₀ (lowCap S W₀ B))
    (e : F x y) (l : t₁ < t₂) : LowRow S c B A (W₀ t₁ x y) (W₀ t₂ x y) x y := by
  refine ⟨p.pair_lo h e e l,p.bound.toSizes,p.tiny e _,p.tiny e _,?_,p.trim e,
    s e _⟩
  linarith only [mul_le_mul_of_nonneg_right p.bound.jr.1 (p.mixed e t₁).pd.le,
    mul_le_mul_of_nonneg_left (p.grow e e l) (pow_pos p.bound.pc 3).le]

theorem high (h : Above S F W₀ c) (s : ShortLegs S c F W₀ (highCap S B))
    (e : F x y) (l : t₁ < t₂) (r : t₂ < t₃) :
    HighRow S c B A (W₀ t₁ x y) (W₀ t₂ x y) (W₀ t₃ x y) x y := by
  refine ⟨p.bound.toSizes,p.pair_hi h e l,p.pair_hi h e r,p.pair_hi h e (l.trans r),
    p.tiny e _,p.tiny e _,p.tiny e _,?_,p.bound.big_step (p.mixed e t₂).pd (p.grow e e r),
    (p.small e e _).2,s e _⟩
  linarith only [mul_le_mul_of_nonneg_right p.bound.jr.2 (p.mixed e t₁).pd.le,
    mul_le_mul_of_nonneg_left (p.grow e e l) (pow_pos p.bound.pc 5).le]

end Block

end
end Voronoi.Chords
