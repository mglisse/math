import Voronoi.TwoScales.Inside
import Voronoi.ContactOrder.Both

/-!
# Radius bands for the subsets that survive recovery
-/

namespace Voronoi.TwoScales

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {a t : Finset S.label → ℝ}
open Breadth Paths Copies SpatialTree
variable {β : Type} [Fintype β] {π₀ : β → S.label} {name : S.label → S.label → β}
variable {W₀ : Chords.Table S n} {L₀ : Finset S.label → S.label → S.label → ℝ} {e : Bool}

def in_band : Subsets.Test ℤ := fun c L T X =>
  ∀ x ∈ T, ‖(L x).residual X‖ ∈ Set.Icc ((2:ℝ)^c) (2*(2:ℝ)^c)

theorem stable : Subsets.Stable in_band := by
  intro α q _ A T c X _ h x m
  exact h x.val (mem_subtype.mp m)

theorem valid_at (j₀ : ℕ) : Guard.Bound (χ:=χ) (Subsets.Valid in_band) (Agreement.Bound j₀) := by
  obtain ⟨f,s,r⟩ := OneBand.marks χ j₀
  refine ⟨f,s,?_⟩
  rintro S ⟨c,h⟩
  have p : 0 < (2:ℝ)^c := by positivity
  have b : ContactOrder.band (S.scaled p) := by
    intro i m
    obtain ⟨x,l⟩ := card_pos.mp (by rw [S.s.size i m]; omega)
    have z := h i m x l
    rw [(S.s.mark i m).radius x l] at z
    rw [S.scaled_r]
    exact ⟨(one_le_div p).mpr z.1,(div_le_iff₀ p).mpr z.2⟩
  exact r (S.scaled p) b

theorem valid : Guard.Bound (χ:=χ) (Subsets.Valid in_band) := 
  (valid_at 1).classical_rate

def tagAt (S : Sample R3 χ) := Subsets.tag S (fun i _ => Guard.band S i)

theorem radius_count_at (j₀ : ℕ) : ∃ f, Agreement.Bound j₀ f ∧ ∀ S : Sample R3 χ,
    Hulls.Projects S (tagAt S) (f (levels S.n)) := by
  obtain ⟨v,p,t⟩ := Subsets.bills_at (χ:=χ) (P:=in_band) stable (valid_at (χ:=χ) j₀)
  refine ⟨_,p.add (Agreement.Bound.const 1),?_⟩
  intro S
  refine Subsets.projects t ?_
  intro i m T s _ x h
  change ‖(S.L x).residual (S.X i)‖ ∈ Set.Icc ((2:ℝ)^Dyadic.idx (S.r i)) _
  rw [(S.s.mark i m).radius x (s h)]
  exact Dyadic.band (S.positive_r i m) rfl

theorem radius_count : ∃ f, Repetition.Small f ∧ ∀ S : Sample R3 χ,
    Hulls.Projects S (tagAt S) (f (levels S.n)) := by
  obtain ⟨f,p,t⟩ := radius_count_at (χ:=χ) 1
  exact ⟨f,p.small,t⟩

variable {X₀ : Finset R3} {f : SpatialTree.Levels X₀} {p q₀ : ↥S.M → Node f}

def Comparable (S : Sample R3 χ) (p q₀ : ↥S.M → Node f) :=
  ∀ (i j : ↥S.M) (e : S.label × S.label), e ∈ two i.val → e ∈ two j.val →
    ∀ Z, p i ≤ Z → Z ≤ q₀ i → p j ≤ Z → Z ≤ q₀ j → S.r j.val ≤ 64*S.r i.val

theorem same (h : Comparable S p q₀) (e : S.label × S.label) (Z : Node f)
    (i j : ↥S.M) (m : e ∈ two i.val) (n : e ∈ two j.val)
    (l : p i ≤ Z) (r : Z ≤ q₀ i) (u : p j ≤ Z) (v : Z ≤ q₀ j)
    (eq : Dyadic.color 6 (S.r i.val) = Dyadic.color 6 (S.r j.val)) :
    Guard.band S i.val = Guard.band S j.val := by
  have a := S.positive_r _ i.property
  have b := S.positive_r _ j.property
  have k : (64:ℝ) ≤ 2^6 := by norm_num
  apply le_antisymm
  · exact le_of_not_gt fun t => (Dyadic.gap k b a eq.symm t).not_ge (h j i e n m Z u v l r)
  exact le_of_not_gt fun t => (Dyadic.gap k a b eq t).not_ge (h i j e m n Z l r u v)

theorem radius_local (h : Comparable S p q₀) : Local S (tagAt S) p q₀ 113 := by
  intro e Z W b
  choose i T s m t l r using fun c : ↥W => b c.val c.property
  have pair (c : ↥W) : e ∈ two (i c).val := by
    obtain ⟨x,y,d⟩ := mem_two.mp (m c)
    exact mem_two.mpr ⟨s c x,s c y,d⟩
  let code := fun c : ↥W => if 3 ≤ (T c).card then
    some ((T c).image S.color,Dyadic.color 6 (S.r (i c).val)) else none
  have inj : Function.Injective code := by
    intro a b eq
    apply Subtype.ext
    rw [← t a,← t b]
    unfold tagAt Subsets.tag
    unfold code at eq
    split_ifs at eq ⊢
    · obtain ⟨u,v⟩ := Prod.mk.inj (Option.some.inj eq)
      exact congrArg some (Prod.ext u (same h e Z _ _ (pair a) (pair b) (l a) (r a) (l b) (r b) v))
    rfl
  have k := Fintype.card_le_of_injective code inj
  rw [Fintype.card_coe,Fintype.card_option,Fintype.card_prod,Fintype.card_finset,
    Fintype.card_fin,Fintype.card_fin] at k
  exact k.trans (Nat.add_le_add_right (Nat.mul_le_mul_right 7
    (Nat.pow_le_pow_right (by decide : 0 < 2) (show S.k+2 ≤ 4 by have := S.small; omega))) 1)

end
end Voronoi.TwoScales
