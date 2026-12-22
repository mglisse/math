import Voronoi.Paths.Widths
import Voronoi.Aspect.Count

/-!
# From exact winners to the count for a fixed cardinality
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

def Eligible {α : Type} (L : α → Site R3) (d h : Finset α → ℝ) (k : ℕ) (I : Finset α) :=
  I.card = k+2 ∧ ∃ X, Exact L I X ∧
    d I = Metric.diam ((fun j => (L j).foot X) '' (I : Set α)) ∧ Width L I X (h I)

/-- A hereditary condition on two scalar measurements of each chosen mark. -/
structure Rule where
  ok : ∀ {α : Type}, (Finset α → ℝ) → (Finset α → ℝ) → Finset (Finset α) → Prop
  sub : ∀ {α : Type} {d h : Finset α → ℝ} {M I}, ok d h M → I ⊆ M → ok d h I

def Rule.applies (r : Rule) (S : Sample R3 χ) := ∃ d h,
  (∀ i ∈ S.M, d i = S.d i ∧ Width S.L i (S.X i) (h i)) ∧ r.ok d h S.M

theorem Rule.count (z : Rule) (b : Guard.Bound (χ:=none) z.applies) :
    ∃ (C : ℝ) (r : ℕ), 0 < C ∧
    ∀ {α : Type} [Fintype α] [LinearOrder α], 1 ≤ Fintype.card α →
    ∀ (L : α → Site R3), Skew L → ∀ k : ℕ, 1 ≤ k → k ≤ 2 →
    ∀ d h : Finset α → ℝ, ∀ A : Finset (Finset α), (∀ i ∈ A, Eligible L d h k i) →
    z.ok d h A →
      (A.card:ℝ) ≤ C * (Count.support A).card * (1+Real.log (1+Real.log (Fintype.card α:ℝ)))^r := by
  obtain ⟨f,p,t⟩ := b
  obtain ⟨j,v⟩ := ((Repetition.Small.const 256).mul p).bound
  refine ⟨_,j,Repetition.constant_pos (by decide : 0 < 1) 0 j,?_⟩
  intro α _ _ n L sk k kk cap d₀ h₀ A h law
  let Q := fun i X d => d₀ i = d ∧ Width L i X (h₀ i)
  have choose (i) (m : i ∈ A) :
      i.card = k+2 ∧ ∃ X r d, Mark L i X r d ∧ Q i X d := by
    obtain ⟨l,X,u,v⟩ := h _ m
    have e : Leads none L i X := u
    obtain ⟨r,z,w⟩ := e.mark (fun _ _ _ _ ne => sk.feet ne X) (by omega)
    refine ⟨l,X,r,z,w,?_⟩
    rwa [Aspect.diameter w] at v
  obtain ⟨U,sub,many,s,w⟩ := color_marks sk cap choose
  let S : Sample R3 := ⟨α,n,L,sk,k,kk,cap,U,s⟩
  have u := card_le_card (support_mono sub)
  have e : z.applies S := ⟨d₀,h₀,w,z.sub law sub⟩
  have size := (t S e).trans (Nat.mul_le_mul_right _ u)
  have z : A.card ≤ 1 * (((Nat.log 2 (levels (Fintype.card α))+2)^j *
      (levels (Fintype.card α))^0) * (Count.support A).card) := by
    rw [one_mul,pow_zero,mul_one]
    apply le_trans _ (Nat.mul_le_mul_right _ (v _))
    exact many.trans ((Nat.mul_le_mul_left 256 size).trans_eq (by ring))
  simpa only [pow_zero,mul_one] using Repetition.convert_count n z

def growth (K : ℝ) : Rule where
  ok d h M := ∀ i ∈ M, ∀ j ∈ M, Law K d h i j
  sub f s := fun _ h _ g => f _ (s h) _ (s g)

theorem growing_bound (pk : 2 ≤ K) : Guard.Bound (χ:=none) (growth K).applies := by
  obtain ⟨V⟩ := LinearSlice.motion
  obtain ⟨P⟩ := AngularScale.angles
  obtain ⟨f,p,t⟩ := all_paths V P pk
  refine ⟨f,p,?_⟩
  rintro S ⟨d,h,q,l⟩
  exact t S (fits (d₀:=d) (h₀:=h) q l)

end
end Voronoi.Paths

