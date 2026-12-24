import Voronoi.Powers.Spread
import Voronoi.Soft.Count

/-!
# Only one pair in a triple can be shorter than half the diameter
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
def ShortAt (S : Sample R3 χ) (i : Finset S.label) (x y : S.label) :=
  2*length S i x y < S.d i

theorem swap (w : ShortAt S i x y) : ShortAt S i y x := by
  rwa [ShortAt,length_comm]

theorem same (sz : i.card = 3) (f : S.Hit i x y) (g : S.Hit i x u)
    (b : ShortAt S i x y) (c : ShortAt S i x u) : u = y := by
  by_contra ne
  have eq : i = {x,y,u} := by
    symm
    apply eq_of_subset_of_card_le
    · intro w mw
      simp only [mem_insert,mem_singleton] at mw
      rcases mw with rfl|rfl|rfl
      · exact f.left
      · exact f.right
      exact g.right
    simp [f.ne,g.ne,Ne.symm ne,sz]
  have near (z) (l : z ∈ i) : 2*length S i x z < S.d i := by
    rw [eq] at l
    simp only [mem_insert,mem_singleton] at l
    rcases l with rfl|rfl|rfl
    · simpa [length] using S.positive_d _ f.mem
    · exact b
    exact c
  obtain ⟨a,b,t,e⟩ := Bundle.achieved f.mem
  rw [← Clusters.length_dist] at e
  have r := Clusters.triangle S i a x b
  rw [length_comm S i a x] at r
  linarith only [e,r,near _ t.left,near _ t.right]

theorem one_pair {P : S.label → S.label → Prop}
    (rev : ∀ {x y}, P x y → P y x)
    (one : ∀ {x y z}, S.Hit i x y → S.Hit i x z → P x y → P x z → z = y)
    (sz : i.card = 3) (f : S.Hit i x y) (g : S.Hit i u v)
    (b : P x y) (c : P u v) :
    (u = x ∧ v = y) ∨ (u = y ∧ v = x) := by
  by_cases a : u = x
  · subst u; exact .inl ⟨rfl,one f g b c⟩
  by_cases l : u = y
  · subst u; exact .inr ⟨rfl,one f.symm g (rev b) c⟩
  by_cases r : v = x
  · subst v; exact .inr ⟨one f g.symm b (rev c),rfl⟩
  by_cases q : v = y
  · subst v; exact .inl ⟨one f.symm g.symm (rev b) (rev c),rfl⟩
  have m : ({u,v} : Finset S.label) ⊆ (i.erase x).erase y := by
    intro w mw
    simp only [mem_insert,mem_singleton] at mw
    rcases mw with rfl|rfl
    · exact mem_erase.mpr ⟨l,mem_erase.mpr ⟨a,g.left⟩⟩
    exact mem_erase.mpr ⟨q,mem_erase.mpr ⟨r,g.right⟩⟩
  have t := card_le_card m
  rw [card_erase_of_mem (mem_erase.mpr ⟨f.ne.symm,f.right⟩),card_erase_of_mem f.left,sz] at t
  simp [g.ne] at t

theorem unique (sz : i.card = 3) (f : S.Hit i x y) (g : S.Hit i u v)
    (b : ShortAt S i x y) (c : ShortAt S i u v) :
    (u = x ∧ v = y) ∨ (u = y ∧ v = x) :=
  one_pair (P:=ShortAt S i) swap (same sz) sz f g b c

theorem symmetry (S : Sample R3 χ) (x y : S.label) :
    Bundle.gap (S.L x).u (S.L y).u = Bundle.gap (S.L y).u (S.L x).u := by
  rw [Bundle.gap,Bundle.gap,dist_comm (S.L x).u (S.L y).u,dist_eq_norm (S.L x).u,
    dist_eq_norm (S.L y).u (-(S.L x).u),sub_neg_eq_add,sub_neg_eq_add,add_comm]

end
end Voronoi.Powers
