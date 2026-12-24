import Voronoi.Branches.Plan

/-!
# Reading records for the last two or more labels of a mark
-/

namespace Voronoi.Branches

open Finset Exponent Exponent.Count Rounding
open scoped Classical
noncomputable section

variable {α ι β γ δ : Type} [Fintype α] [LinearOrder α] [Fintype ι]
variable [Fintype γ] [PartialOrder γ] [LinearOrder δ]
variable {p q : ι → γ} {g : ι → Finset α} {i j t u : ι}
variable {S T : Finset α} {x y : α} {e : α × α} {U V : Finset ι}
variable {a b c d r s : γ} {w v : γ → δ} {A B : Finset γ}
variable {C D F G K L M n m h k : ℕ}

variable {H : α × α → Finset γ} {out : γ → α → Finset α}
variable {R : Finset (γ × Finset α)}

def Meets (p q : ι → γ) (A : Finset γ) (i : ι) :=
  ∃ d ∈ A, p i ≤ d ∧ d ≤ q i

def Supplies (g : ι → Finset α) (p q : ι → γ) (H : α × α → Finset γ)
    (R : Finset (γ × Finset α)) : Prop :=
  ∀ ⦃i S⦄, S ⊆ g i → 2 ≤ S.card → (∀ e ∈ two S, Meets p q (H e) i) →
    ∃ d, (d,S) ∈ R ∧ p i ≤ d ∧ d ≤ q i

def book (H : α × α → Finset γ) (R : Finset (γ × Finset α)) :=
  R ∪ univ.biUnion fun e : α × α => (H e).image fun a => (a,({e.1,e.2} : Finset α))

omit [Fintype γ] [PartialOrder γ] in
theorem book_size (H : α × α → Finset γ) (R : Finset (γ × Finset α)) :
    (book H R).card ≤ R.card + ∑ e, (H e).card :=
  (card_union_le _ _).trans (Nat.add_le_add_left
    (card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le)) _)

/-- Start nodes of usable arcs for this set of labels. -/
def startsAt (p q : ι → γ) (H : α × α → Finset γ) (out : γ → α → Finset α)
    (i : ι) (S : Finset α) :=
  univ.filter fun a => a ≤ p i ∧ ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧
    (a ∈ H (x,y) ∨ a ∈ H (y,x)) ∧ ∀ z, a ≤ z → z ≤ q i → y ∈ out z x

def Readable (p q : ι → γ) (H : α × α → Finset γ) (out : γ → α → Finset α)
    (i : ι) (S : Finset α) (R : Finset (γ × Finset α)) :=
  ∃ d T, (d,T) ∈ book H R ∧ 2 ≤ T.card ∧ T.card ≤ S.card ∧
    S ∈ Storage.generate (out d) T (S.card - T.card) ∧ d ≤ q i ∧
    (p i ≤ d ∨ d ∈ startsAt p q H out i S)

omit [Fintype ι] in
theorem read_points (v : Service g p q H out) (z : Supplies g p q H R)
    (s : S ⊆ g i) (u : 2 ≤ S.card) (h : ¬(startsAt p q H out i S).Nonempty) :
    Readable p q H out i S R := by
  have yes (e) (m : e ∈ two S) : Meets p q (H e) i := by
    obtain ⟨x,y,t⟩ := mem_two.mp m
    rcases v (i:=i) (e:=e) (mem_two.mpr ⟨s x,s y,t⟩) with l|⟨d,w,l,a,b,e₁,k⟩
    · exact l
    exfalso
    rcases e₁ with rfl|rfl
    · exact h ⟨d,mem_filter.mpr ⟨mem_univ _,l,a,x,b,y,t.ne,.inl w,k⟩⟩
    exact h ⟨d,mem_filter.mpr ⟨mem_univ _,l,a,y,b,x,t.ne',.inr w,k⟩⟩
  obtain ⟨d,r,l,b⟩ := z s u yes
  exact ⟨d,S,mem_union_left _ r,u,le_rfl,by simp [Storage.generate],b,.inl l⟩

omit [Fintype ι] in
theorem read_pair (low : ∀ i, p i ≤ q i) (u : S.card = 2)
    (h : (startsAt p q H out i S).Nonempty) : Readable p q H out i S R := by
  obtain ⟨d,m⟩ := h
  obtain ⟨l,x,hx,y,hy,ne,e,_⟩ := (mem_filter.mp m).2
  refine ⟨d,S,mem_union_right _ ?_,u.ge,le_rfl,by simp [Storage.generate],
    l.trans (low _),.inr m⟩
  rcases e with e|e
  · have s : ({x,y} : Finset α) ⊆ S := insert_subset hx (singleton_subset_iff.mpr hy)
    have r := eq_of_subset_of_card_le s (by simp [ne,u])
    exact mem_biUnion.mpr ⟨(x,y),mem_univ _,mem_image.mpr ⟨d,e,Prod.ext rfl r⟩⟩
  have s : ({y,x} : Finset α) ⊆ S := insert_subset hy (singleton_subset_iff.mpr hx)
  have r := eq_of_subset_of_card_le s (by simp [ne.symm,u])
  exact mem_biUnion.mpr ⟨(y,x),mem_univ _,mem_image.mpr ⟨d,e,Prod.ext rfl r⟩⟩

end
end Voronoi.Branches
