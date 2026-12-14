import Voronoi.Levels.Extremes
import Voronoi.Levels.EndCost

/-!
# Two large points cannot lie on the same section
-/

namespace Voronoi.Levels

open Exponent Exponent.Nearest Arbitrary Set Filter Finset
open scoped Classical Topology

variable {α : Type} {L B : α → Site R3} {S T U V : Finset α}
variable {i j k l : α} {x y z p v o : R3} {t r s : ℝ} {a b d m n G : ℕ}

variable {C : Cell L} {A : Finset (Cell L)}

variable [Fintype α] {W : Set R3} {P : Finset R3} {g : R3 → ℝ}

structure Valid (L : α → Site R3) (o x : R3) (P : Finset R3) (W : Set R3) : Prop where
  center : x ∈ P
  triples : Triples L o x W
  pairs : PairCuts L o x W
  sub : ∀ y ∈ W, winners L y ⊆ winners L x
  drive : ∀ y ∈ W, Allows L x y (patch P x)

theorem valid (r : Ready L o x) (m : x ∈ P) (lines : Distinct L) :
    ∃ W ∈ 𝓝 x, Valid L o x P W := by
  have g : ∀ᶠ W in (𝓝 x).smallSets, Valid L o x P W := by
    filter_upwards [triple_near r,pair_cuts r lines,(winners_near L x).smallSets,
      (allows_near L (patch_near P x)).smallSets] with W a b c d
    exact ⟨m,a,b,c,d⟩
  obtain ⟨V,l,b⟩ := eventually_smallSets.mp g
  exact ⟨V,l,b V Set.Subset.rfl⟩

omit [Fintype α] in
theorem overlap (r : Rich L T x) (n : 12 ≤ T.card) (a : U ⊆ T) (b : V ⊆ T)
    (p : 7*T.card < 8*U.card) (q : 7*T.card < 8*V.card) :
    ∃ S, S ⊆ U ∧ S ⊆ V ∧ S ⊆ singles L T x ∧ S.card = 3 := by
  have u := Finset.card_le_card (Finset.union_subset a b)
  have f := card_union_add_card_inter U V
  have g := Finset.card_le_card
    (Finset.union_subset (Finset.inter_subset_left (s₂:=V) |>.trans a) (singles_sub (L:=L) (x:=x)))
  have h := card_union_add_card_inter (U ∩ V) (singles L T x)
  obtain ⟨S,m,k⟩ := Finset.exists_subset_card_eq
    (show 3 ≤ ((U ∩ V) ∩ singles L T x).card by have := r.2; omega)
  exact ⟨S,m.trans (Finset.inter_subset_left.trans Finset.inter_subset_left),
    m.trans (Finset.inter_subset_left.trans Finset.inter_subset_right),
    m.trans Finset.inter_subset_right,k⟩

def Big (L : α → Site R3) (x y : R3) :=
  7 * mult L x < 8 * mult L y

theorem Valid.unique (w : Valid L o x P W) (h : Start o x C) (a : y ∈ W) (b : z ∈ W)
    (e : H o y = H o z) (u : Big L x y) (v : Big L x z) : y = z := by
  obtain ⟨S,r,s,t,n⟩ := overlap h.rich h.large (w.sub y a) (w.sub z b) u v
  exact w.triples S (singles_triple (exact_winners _ _).tied t n) y a z b e
    (sub_ties (exact_winners _ _).tied r) (sub_ties (exact_winners _ _).tied s)

def AtEnd (L : α → Site R3) (o x : R3) (P : Finset R3) (W : Set R3) (t : ℝ) (y : R3) :=
  End L P (x,y) ∧ y ∈ W ∧ H o y = t

def StartsHere (L : α → Site R3) (o x : R3) (P : Finset R3)
    (W : Set R3) (t : ℝ) (C : Cell L) :=
  (∃ y ∈ W, H o y = t ∧ Big L x y ∧ y ∈ C.part) ∨
  (∃ y, AtEnd L o x P W t y ∧ y ∈ closure C.part)

theorem Valid.end_of_small (w : Valid L o x P W) (h : Start o x C)
    (c : Candidate C o W t y) (f : ¬ Big L x y) :
    AtEnd L o x P W t y ∧ y ∈ closure C.part := by
  obtain ⟨a,b,e,n⟩ := c
  exact ⟨⟨⟨w.center,w.sub y a,(h.sub b).2,n,le_of_not_gt f,w.drive y a⟩,a,e⟩,b⟩

theorem Valid.charges (w : Valid L o x P W) (v : W ∈ 𝓝 x)
    (r : Ready L o x) (lines : Distinct L) (h : Start o x C) :
    ∀ᶠ t in 𝓝[>] (H o x), StartsHere L o x P W t C := by
  filter_upwards [h.candidates r lines v] with t e
  rcases e with ⟨y,c,m⟩|⟨y,z,a,b,n⟩
  · by_cases s : Big L x y
    · exact .inl ⟨y,c.1,c.2.2.1,s,m⟩
    · exact .inr ⟨y,w.end_of_small h c s⟩
  · right
    by_cases s : Big L x y
    · have f : ¬ Big L x z := fun l =>
        n (w.unique h a.1 b.1 (a.2.2.1.trans b.2.2.1.symm) s l)
      exact ⟨z,w.end_of_small h b f⟩
    · exact ⟨y,w.end_of_small h a s⟩

end Voronoi.Levels
