import Voronoi.Stations.Facing

/-!
# Four disjoint station ranges suffice
-/

namespace Voronoi.Stations

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z z' x' y' : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {a t h w p g : Finset S.label → ℝ}
variable {f : ℕ → ℕ} {root : Finset S.label → Finset S.label}
open Breadth Paths
variable {tag : Keys S n} {axis : Fin n → R3}
variable {b : Frame R3} {B₁ B₂ : Site R3} {D₀ : R3} {α β γ : ℝ}

variable {G : ℝ → ℝ} {I₁ I₂ : Set ℝ}

/-- The sign may vanish anywhere in the interval. -/
def Fixed (I : Set ℝ) (G : ℝ → ℝ) :=
  (∀ T ∈ I, 0 ≤ G T) ∨ ∀ T ∈ I, G T ≤ 0

def Before (I₁ I₂ : Set ℝ) := ∀ T ∈ I₁, ∀ T' ∈ I₂, T < T'

structure Ordered (I₁ I₂ : Set ℝ) : Prop where
  separated : Before I₁ I₂ ∨ Before I₂ I₁
  gap : ∀ T ∈ I₁, ∀ T' ∈ I₂, 10*|T| < |T'|

theorem fixed_of_mono (h : Before I₁ I₂) (w : Monotone G ∨ Antitone G) :
    Fixed I₁ G ∨ Fixed I₂ G := by
  by_contra! deny
  obtain ⟨a,b⟩ := deny
  unfold Fixed at a b
  push Not at a b
  obtain ⟨⟨r,m,u⟩,s,n,v⟩ := a
  obtain ⟨⟨t,l,x⟩,p,k,y⟩ := b
  rcases w with g|g
  · exact x.not_ge (v.le.trans (g (h s n t l).le))
  exact u.not_ge (y.le.trans (g (h r m p k).le))

theorem Ordered.fixed (h : Ordered I₁ I₂) (V : R3) (B₁ B₂ : Site R3) :
    Fixed I₁ (fun T => inner ℝ V (chord B₁ B₂ T)) ∨
    Fixed I₂ (fun T => inner ℝ V (chord B₁ B₂ T)) := by
  let G := fun T => inner ℝ V (chord B₁ B₂ T)
  have w : Monotone G ∨ Antitone G := by
    rcases le_total 0 (inner ℝ V (B₂.u-B₁.u)) with v|v
    · left
      intro T T' lt
      simp only [G,chord_affine,inner_add_right,real_inner_smul_right]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right lt v)
    right
    intro T T' lt
    simp only [G,chord_affine,inner_add_right,real_inner_smul_right]
    exact add_le_add le_rfl (mul_le_mul_of_nonpos_right lt v)
  exact h.separated.elim (fun l => fixed_of_mono l w) (fun l => (fixed_of_mono l w).symm)

theorem Ordered.terms (h : Ordered I₁ I₂) (B₁ B₂ : Site R3) :
    (∀ T ∈ I₁, Dominant B₁ B₂ T) ∨ ∀ T ∈ I₂, Dominant B₁ B₂ T := by
  by_contra! deny
  obtain ⟨⟨r,m,a⟩,t,n,d⟩ := deny
  unfold Dominant at a d
  push Not at a d
  linarith only [a.2,d.1,mul_le_mul_of_nonneg_right (h.gap r m t n).le
    (norm_nonneg (B₂.u-B₁.u)),norm_nonneg (B₂.p-B₁.p)]

private theorem avoid_three (p q r : Fin 4 → Prop)
    (a : ∀ i j, i < j → p i ∨ p j) (d : ∀ i j, i < j → q i ∨ q j)
    (e : ∀ i j, i < j → r i ∨ r j) : ∃ i, p i ∧ q i ∧ r i := by
  let bad (s : Fin 4 → Prop) := univ.filter (fun i => ¬s i)
  have card (s : Fin 4 → Prop) (h : ∀ i j, i < j → s i ∨ s j) : (bad s).card ≤ 1 := by
    refine card_le_one.mpr ?_
    intro i hi j hj
    have u := (mem_filter.mp hi).2
    have v := (mem_filter.mp hj).2
    rcases lt_trichotomy i j with l|l|l
    · exact ((h i j l).elim u v).elim
    · exact l
    exact ((h j i l).elim v u).elim
  by_contra! deny
  have sub : univ ⊆ bad p ∪ bad q ∪ bad r := by
    intro i _
    simp only [bad,mem_union,mem_filter,mem_univ,true_and]
    exact or_iff_not_imp_left.mpr fun g => deny i
      (by by_contra! x; exact g (.inl x)) (by by_contra! y; exact g (.inr y))
  have k := card_le_card sub
  rw [card_univ,Fintype.card_fin] at k
  have l := card_union_le (bad p ∪ bad q) (bad r)
  have m := card_union_le (bad p) (bad q)
  have y := card _ a
  have z := card _ d
  have w := card _ e
  omega

theorem choose_trial (I : Fin 4 → Set ℝ) (o : ∀ ⦃i j⦄, i < j → Ordered (I i) (I j))
    (N V : R3) (B₁ B₂ : Site R3) :
    ∃ i, (∀ T ∈ I i, Dominant B₁ B₂ T) ∧
      Fixed (I i) (fun T => inner ℝ N (chord B₁ B₂ T)) ∧
      Fixed (I i) (fun T => inner ℝ V (chord B₁ B₂ T)) :=
  avoid_three _ _ _ (fun _ _ lt => (o lt).terms _ _) (fun _ _ lt => (o lt).fixed _ _ _)
    (fun _ _ lt => (o lt).fixed _ _ _)

end
end Voronoi.Stations
