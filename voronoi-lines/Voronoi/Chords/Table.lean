import Voronoi.Chords.Margin

/-!
# Witness tables with one original mark per edge in each row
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

abbrev Table (S : Sample R3 χ) (n : ℕ) :=
  Fin n → S.label → S.label → Finset S.label

variable {W₀ : Table S n}

def pass (W₀ : Table S n) (r : Fin q → Fin n) : Table S q := W₀ ∘ r

def Gaps (S : Sample R3 χ) (F : S.label → S.label → Prop) (W₀ : Table S n) (R : ℝ) :=
  ∀ ⦃x y u v⦄, F x y → F u v → ∀ ⦃t s⦄, t < s →
    R*S.d (W₀ t x y) ≤ S.d (W₀ s u v)

structure Run (S : Sample R3 χ) (F : S.label → S.label → Prop) (W₀ : Table S n)
    (c δ R : ℝ) : Prop where
  mixed : ∀ ⦃x y⦄, F x y → ∀ t, Mixed S c (W₀ t x y) x y
  narrow : ∀ ⦃x y⦄, F x y → 402*slope S x y ≤ δ*c
  near : ∀ ⦃x y u v⦄, F x y → F u v → ∀ t s, change S (W₀ t x y) (W₀ s u v) ≤ δ/2
  grow : Gaps S F W₀ R

namespace Run
variable (p : Run S F W₀ c δ R)
include p

theorem take (e : ∀ ⦃x y⦄, G x y → F x y) {r : Fin q → Fin n} (j : StrictMono r) :
    Run S G (pass W₀ r) c δ R :=
  ⟨fun _ _ h t => p.mixed (e h) (r t),fun _ _ h => p.narrow (e h),
    fun _ _ _ _ h k t s => p.near (e h) (e k) (r t) (r s),
    fun _ _ _ _ h k _ _ l => p.grow (e h) (e k) (j l)⟩

theorem sub (e : ∀ ⦃x y⦄, G x y → F x y) : Run S G W₀ c δ R := p.take e strictMono_id

theorem resize (g : Gaps S F W₀ K) : Run S F W₀ c δ K := ⟨p.mixed,p.narrow,p.near,g⟩

theorem shorten (l : K ≤ R) : Run S F W₀ c δ K :=
  p.resize fun _ _ _ _ e h t _ d =>
    (mul_le_mul_of_nonneg_right l (p.mixed e t).pd.le).trans (p.grow e h d)

omit p in
def steps {W₀ : Table S (n+2)} (p : Run S F W₀ c δ R) : Steps S F δ R n where
  row t e := W₀ t e.val.1 e.val.2
  near t u e f := p.near e.property f.property t u
  grow _ _ lt e f := p.grow e.property f.property lt

theorem cap (d : δ ≤ 1) (e : F x y) (f : F u v) (t s) :
    change S (W₀ t x y) (W₀ s u v) ≤ 1 := (p.near e f t s).trans (by linarith only [d])

end Run

theorem tall (m : Mixed S c i x y) (p : 0 < a) (l : a ≤ c)
    (pt : 0 < θ) (ct : θ ≤ 1) (hi : slope S x y ≤ θ) (lo : 100*a*θ ≤ c*slope S x y)
    (t₀ : ‖S.Q i x‖ ≤ a/10*S.d i) (ox : ‖(S.L x).p‖ ≤ E) (oy : ‖(S.L y).p‖ ≤ E)
    (e : E ≤ allowance a*θ*S.d i) : Tall S c a θ E i x y := by
  have sm := l.trans m.cap
  have d := allow p sm
  have v : allowance a ≤ 1 := by linarith only [d,sm]
  have pos : 0 < allowance a := by unfold allowance; positivity
  have t : E ≤ a/10*S.d i := e.trans (mul_le_mul_of_nonneg_right
    ((mul_le_of_le_one_right pos.le ct).trans d) m.pd.le)
  refine ⟨⟨⟨m.toPose,m.hit,p,sm,t₀,?_,oy.trans t⟩,pt,ct,ox,oy,?_,?_,t,?_⟩,l,m.large,lo,
    restrict p sm pt m.pd e⟩
  · exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left l
      (by norm_num : (0:ℝ) ≤ 4)) m.pd.le).trans m.big
  · rw [norm_sub_rev]
    change _ ≤ slope S x y
    linarith only [lo,mul_le_mul_of_nonneg_right m.cap m.ps.le,mul_pos p pt]
  · rw [norm_sub_rev]
    exact hi
  exact e.trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left pt.le v) m.pd.le)

end
end Voronoi.Chords
