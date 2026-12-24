import Voronoi.ContactOrder.Normalize
import Voronoi.Repetition.Pairs

/-!
# From the geometric graph test to one radius range
-/

namespace Voronoi.ContactOrder

open Finset Exponent Exponent.Count Nearest Budget
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j l : Finset S.label} {x y : S.label}
variable {b n k q L C h m : ℕ} {R K ε s t d r u v : ℝ}
open Endpoint Timeline
variable {H F : Finset (Edge S)} {e w z : Edge S} {a : Bool} {P : ListData S b K} {k' : Fin b}

def Test (χ : Option ℕ := none) (budget : (ℕ → ℕ) → Prop := Short.Slow) :=
  ∀ L : ℕ, ∃ (b : ℕ) (K : ℝ) (f : ℕ → ℕ), 0 < b ∧ 1 ≤ K ∧ budget f ∧
    ∀ {S : Sample R3 χ} {H : Finset (Edge S)} {P : ListData S b K},
      P.Valid H L → Cheap H (f (levels S.n))

theorem Test.marks (test : Test χ) :
    ∃ f : ℕ → ℕ, Repetition.Small f ∧ ∀ S : Sample R3 χ, band S →
      S.M.card ≤ (support S.M).card * f (levels S.n) := by
  obtain ⟨D,a⟩ := Spatial.packing (Data × ℝ) (8*3+2)
  obtain ⟨b,K,f,g,o,p,w⟩ := test (D*2)
  obtain ⟨m,c⟩ := Spatial.packing (Data × ℝ) (8*(3*(16*K))+2)
  refine ⟨_,Growth.cost D (Grid.required m b) (Repetition.Small.costs p),?_⟩
  intro S u
  have geo : Geometric (position S) (pairs S) (D*2) b (f (levels S.n)) (16*K) := by
    intro H h A v
    obtain ⟨P,d⟩ := make_lists o u A h v
    exact w d
  have rank : Fintype.card S.label ≤ 2^levels S.n := by simpa only [card_univ] using S.rank_size
  have card : Fintype.card (Time S) ≤ 2^levels S.n := by
    rw [Fintype.card_fin]; exact levels_large _
  exact paired_of_unique (by norm_num) a (by linarith only [o]) c (unique S u)
    (comparable u) g geo rank card (supported S) (small S) S.small S.M (fun _ m => full m)

variable {α : Type} {A : α → Site R3}

/-- Existence of an exact mark with radius in [R,2R]. -/
def InRange (A : α → Site R3) (k : ℕ) (R : ℝ) (i : Finset α) :=
  i.card = k+2 ∧ ∃ X r d, Mark A i X r d ∧ r ∈ Set.Icc R (2*R)

theorem retain [Fintype α] (sk : Skew A) (cap : k ≤ 2)
    {M : Finset (Finset α)} (g : ∀ i ∈ M, InRange A k R i) :
    ∃ U ⊆ M, M.card ≤ 256*U.card ∧
      ∃ s : Colored A U k, ∀ i ∈ U, s.radius i ∈ Set.Icc R (2*R) := by
  let Q := fun (i : Finset α) X (_ : ℝ) => ∀ x ∈ i, ‖(A x).residual X‖ ∈ Set.Icc R (2*R)
  have f (i) (hi : i ∈ M) : i.card = k+2 ∧ ∃ X r d, Mark A i X r d ∧ Q i X d := by
    obtain ⟨z,X,r,d,m,p⟩ := g _ hi
    exact ⟨z,X,r,d,m,fun x h => (m.radius _ h).symm ▸ p⟩
  obtain ⟨U,sub,count,s,t⟩ := Short.color_marks sk cap f
  refine ⟨U,sub,count,s,?_⟩
  intro i hi
  obtain ⟨x,hx⟩ := card_pos.mp (by rw [s.size i hi]; omega)
  rw [← (s.mark i hi).radius x hx]
  exact t _ hi x hx

def Bound :=
  ∃ (C : ℝ) (r : ℕ), 0 < C ∧
    ∀ {α : Type} [Fintype α] [LinearOrder α], 1 ≤ Fintype.card α →
    ∀ (A : α → Site R3), Skew A → ∀ k : ℕ, 1 ≤ k → k ≤ 2 →
    ∀ R : ℝ, 0 < R → ∀ M : Finset (Finset α), (∀ i ∈ M, InRange A k R i) →
      (M.card:ℝ) ≤ C * (support M).card * (1+Real.log (1+Real.log (Fintype.card α:ℝ)))^r

theorem Test.bound (t : Test) : Bound := by
  obtain ⟨f,s,c⟩ := t.marks
  obtain ⟨j,v⟩ := ((Repetition.Small.const 256).mul s).bound
  refine ⟨_,j,Repetition.constant_pos (by decide : 0 < 1) 0 j,?_⟩
  intro α _ _ n A sk k pk cap R r M g
  obtain ⟨U,sub,count,a,h⟩ := retain sk cap g
  let S : Sample R3 := ⟨α,n,A,sk,k,pk,cap,U,a⟩
  have p : band (S.scaled r) := by
    intro i hi
    rw [S.scaled_r]
    exact ⟨(one_le_div r).mpr (h i hi).1,(div_le_iff₀ r).mpr (h i hi).2⟩
  have e : U.card ≤ (support U).card * f (levels (Fintype.card α)) := c _ p
  have u := card_le_card (support_mono sub)
  have size := e.trans (Nat.mul_le_mul_right _ u)
  have z : M.card ≤ 1 * (((Nat.log 2 (levels (Fintype.card α))+2)^j *
      (levels (Fintype.card α))^0) * (support M).card) := by
    rw [one_mul,pow_zero,mul_one]
    apply le_trans _ (Nat.mul_le_mul_right _ (v _))
    exact count.trans ((Nat.mul_le_mul_left 256 size).trans_eq (by ring))
  simpa only [pow_zero,mul_one] using Repetition.convert_count n z

end
end Voronoi.ContactOrder
