import Voronoi.Powers.Mix
import Voronoi.Powers.Count

/-!
# Choosing a power range for a triple without a chordwise upper bound
-/

namespace Voronoi.Powers

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {a t : Finset S.label → ℝ}
open Breadth Paths
open Precision
variable {b₀' : Finset S.label → ℕ} {r₀ s₀ : ℕ} {T₀ U₀ : Finset S.label}

open ShortPairs

def Triples (m : ℕ) (S : Sample R3 χ) := ∀ i ∈ S.M, i.card = 3 ∧ ∃ n,
  (ceiling n*Visits.width S i i ≤ S.d i ∨ ceiling n ≤ 2) ∧
  ∀ x y, S.Hit i x y → S.d i ≤ ceiling (n+m)*width S i x y

theorem sufficient (h : Triples m S) (bad : ∀ i ∈ S.M, ¬Soft.Large S 4 i) :
    Mixed m S := by
  choose! b lo hi using fun i mi => (h i mi).2
  refine ⟨b,fun _ _ _ l => hi _ l.mem _ _ l,?_,?_⟩
  · intro i mi T sub sz x mx y my
    rcases lo _ mi with a|a
    · have eq : T = i := eq_of_subset_of_card_le sub (by rw [(h i mi).1]; exact sz)
      subst T
      obtain ⟨u,v,f,e⟩ := Bundle.achieved mi
      rw [← Clusters.length_dist] at e
      refine ⟨u,f.left,v,f.right,?_⟩
      have u₀ : ‖side S i x y‖ ≤ Visits.width S i i := Visits.upper i mx my
      linarith only [(mul_le_mul_of_nonneg_left u₀ (pos (b i)).le).trans a,e,S.positive_d _ mi]
    exact ⟨x,mx,y,my,mul_le_mul a (side_le _ _ _ _) (norm_nonneg _) zero_le_two⟩
  intro i x y f w
  have large : width S i x y < Bundle.gap (S.L x).u (S.L y).u * S.d i :=
    lt_of_not_ge (fun v => bad _ f.mem
      (enough (h _ f.mem).1 f (lo _ f.mem) w (pos _).le v))
  apply le_of_mul_le_mul_right _ (S.positive_d _ f.mem)
  rw [one_mul,mul_assoc]
  exact (hi _ f.mem x y f).trans (mul_le_mul_of_nonneg_left large.le (pos _).le)

theorem ranges (k : ℕ)
    (h : ∀ i ∈ S.M, i.card = 3 ∧ ∀ x y, S.Hit i x y →
      S.d i ≤ (2*S.d i/Visits.width S i i)^k*width S i x y) :
    Triples (Nat.log 2 k+3) S := by
  intro i mi
  obtain ⟨sz,w⟩ := h i mi
  let Q := S.d i/Visits.width S i i
  have p := Visits.positive mi (Subset.refl _) (by omega)
  have pd := S.positive_d _ mi
  have pq : 0 < Q := div_pos pd p
  let R := max 2 Q
  have a : 2 ≤ R := le_max_left ..
  obtain ⟨n,l,r⟩ := index a k
  refine ⟨sz,n,?_,?_⟩
  · rcases le_max_iff.mp l with u|u
    · exact .inr u
    exact .inl ((le_div_iff₀ p).mp u)
  intro x y g
  refine (w x y g).trans (mul_le_mul_of_nonneg_right ?_ (le_max_of_le_left (norm_nonneg _)))
  have e : 2*S.d i/Visits.width S i i ≤ R^2 := by
    rw [mul_div_assoc,sq]
    exact mul_le_mul a (le_max_right ..) pq.le (zero_le_two.trans a)
  calc
    _ ≤ (R^2)^k := pow_le_pow_left₀ (by positivity) e k
    _ = (R^k)^2 := by rw [← pow_mul,← pow_mul,mul_comm]
    _ ≤ ceiling (n+(Nat.log 2 k+2))^2 := pow_le_pow_left₀ (pow_nonneg (zero_le_two.trans a) _) r _
    _ = _ := (twice _).symm

end
end Voronoi.Powers
