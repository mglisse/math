import Voronoi.Exponent.SpatialFailures

/-!
# Abstract balanced subdivisions

A singleton child ends the stage, at a possible cost of one paid
step. All other children shrink by at least the factor L. Ordinary
moves are counted only among nonsingleton children.
-/

namespace Voronoi.Exponent

open Finset
open scoped Classical

variable {α : Type*} {S T : Finset α} {F : Finset (Finset α)} {B R L : ℕ}

structure Division (S : Finset α) (F : Finset (Finset α)) (B L : ℕ) : Prop where
  inside : ∀ U ∈ F, U ⊆ S
  nonempty : ∀ U ∈ F, U.Nonempty
  cover : ∀ x ∈ S, ∃ U ∈ F, x ∈ U
  disjoint : (F : Set (Finset α)).PairwiseDisjoint id
  count : F.card ≤ B
  shrink : ∀ U ∈ F, U.card = 1 ∨ U.card*L ≤ S.card

theorem Division.unique (p : Division S F B L) {U V : Finset α} {x : α}
    (hu : U ∈ F) (hv : V ∈ F) (xu : x ∈ U) (xv : x ∈ V) : U = V := by
  by_contra ne
  exact disjoint_left.mp (p.disjoint hu hv ne) xu xv

noncomputable def singles (S : Finset α) : Finset (Finset α) := S.image fun x => {x}

theorem mem_singles {U : Finset α} : U ∈ singles S ↔ ∃ x ∈ S, ({x} : Finset α) = U :=
  mem_image

theorem single_division (small : S.card ≤ B) (L : ℕ) : Division S (singles S) B L := by
  refine ⟨?_,?_,?_,?_,card_image_le.trans small,?_⟩
  · intro U hu
    obtain ⟨x,hx,rfl⟩ := mem_singles.mp hu
    exact singleton_subset_iff.mpr hx
  · intro U hu
    obtain ⟨x,_,rfl⟩ := mem_singles.mp hu
    exact singleton_nonempty _
  · intro x hx
    exact ⟨{x},mem_singles.mpr ⟨x,hx,rfl⟩,mem_singleton_self _⟩
  · intro U hu V hv ne
    obtain ⟨x,_,rfl⟩ := mem_singles.mp hu
    obtain ⟨y,_,rfl⟩ := mem_singles.mp hv
    exact disjoint_left.mpr fun _ a b => ne (by rw [← mem_singleton.mp a,← mem_singleton.mp b])
  · intro U hu
    obtain ⟨x,_,rfl⟩ := mem_singles.mp hu
    exact .inl (card_singleton _)

namespace Spatial

variable {E : Type*} [MetricSpace E] {S T A : Finset E} {F : Finset (Finset E)}
variable {M D ℓ : ℕ} {K : ℝ}

noncomputable def failures (F : Finset (Finset E)) (A : Finset E) (K : ℝ) :=
  F.filter fun U => 1 < U.card ∧ Fails A U K

structure DivisionAt (S : Finset E) (F : Finset (Finset E)) (K : ℝ) (B L R : ℕ) : Prop
    extends Division S F B L where
  ordinary : ∀ A : Finset E, (failures F A K).card ≤ R

theorem single_spatial (small : S.card ≤ B) (K : ℝ) (L R : ℕ) :
    DivisionAt S (singles S) K B L R := by
  refine ⟨single_division small L,fun A => ?_⟩
  have empty : failures (singles S) A K = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro U hu
    obtain ⟨a,b,_⟩ := mem_filter.mp hu
    obtain ⟨x,_,rfl⟩ := mem_singles.mp a
    simp at b
  simp [empty]

/-- The extra child is the remaining part, if any. -/
noncomputable def join (F : Finset (Finset E)) (T : Finset E) :=
  if T.Nonempty then insert T F else F

omit [MetricSpace E] in
theorem mem_join {U : Finset E} :
    U ∈ join F T ↔ U ∈ F ∨ (U = T ∧ T.Nonempty) := by
  unfold join
  split <;> simp_all [or_comm]

theorem Split.division (p : Split S F T ℓ M) (pl : 0 < ℓ) (pack : Packing E 1 D)
    (pd : 0 < D) (size : D*ℓ*L ≤ S.card) (many : F.card ≤ B) :
    Division S (join F T) (B+1) L := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro U hu
    rcases mem_join.mp hu with f|⟨rfl,_⟩
    · exact (p.full U f).1
    · exact p.rest.1
  · intro U hu
    rcases mem_join.mp hu with f|⟨rfl,ne⟩
    · exact card_pos.mp (pl.trans_le (p.full U f).2.1)
    · exact ne
  · intro x hx
    rcases mem_union.mp (p.cover hx) with a|a
    · exact ⟨T,mem_join.mpr (.inr ⟨rfl,x,a⟩),a⟩
    obtain ⟨U,hu,h⟩ := mem_biUnion.mp a
    exact ⟨U,mem_join.mpr (.inl hu),h⟩
  · intro U hu V hv ne
    rcases mem_join.mp hu with f|⟨rfl,_⟩ <;> rcases mem_join.mp hv with g|⟨rfl,_⟩
    · exact p.pairwise f g ne
    · exact p.disjoint _ f
    · exact (p.disjoint _ g).symm
    · exact (ne rfl).elim
  · unfold join
    split
    · exact (card_insert_le _ _).trans (Nat.add_le_add_right many 1)
    · omega
  · intro U hu
    apply Or.inr
    refine le_trans (Nat.mul_le_mul_right L ?_) size
    rcases mem_join.mp hu with f|⟨rfl,_⟩
    · exact p.upper pack pl f
    · exact p.rest.2.le.trans (Nat.le_mul_of_pos_left _ pd)

theorem Split.ordinary {h : ℕ} (p : Split S F T ℓ M) (pk : 0 ≤ K) (pl : 0 < ℓ)
    (pack : Packing E (2*(K+1)) D) (levels : gapFactor M*(2*(K+1)) ≤ 2^h) :
    (failures (join F T) A K).card ≤ h*D+2 := by
  have sub : failures (join F T) A K ⊆ insert T (failures F A K) := by
    intro U hu
    obtain ⟨f,g⟩ := mem_filter.mp hu
    rcases mem_join.mp f with a|⟨rfl,_⟩
    · exact mem_insert_of_mem (mem_filter.mpr ⟨a,g⟩)
    · exact mem_insert_self _ _
  have bound := p.failed (A:=A) (filter_subset _ _ : failures F A K ⊆ F) pk pl pack levels
    (fun U hu => (mem_filter.mp hu).2.2)
  exact (card_le_card sub).trans ((card_insert_le _ _).trans (Nat.add_le_add_right bound 1))

/-- A fixed fraction of B is the shrink factor. This is obtained
by ℓ = floor(|S|/B)+1 when |S| > B. -/
theorem division_exists {D' h : ℕ}
    (size : S.card ≤ M) (pack : Packing E 1 D) (pd : 0 < D)
    (pk : 0 ≤ K) (fat : Packing E (2*(K+1)) D')
    (levels : gapFactor M*(2*(K+1)) ≤ 2^h)
    (pb : 0 < B) (large : 2*D*L ≤ B) :
    ∃ F, DivisionAt S F K (B+1) L (h*D'+2) := by
  rcases le_or_gt S.card B with small|big
  · exact ⟨_,single_spatial (small.trans (Nat.le_succ B)) K L _⟩
  let ℓ := S.card/B+1
  have pos : 1 < ℓ := Nat.succ_lt_succ (Nat.div_pos big.le pb)
  have pl := Nat.zero_lt_of_lt pos
  have wide : D*ℓ*L ≤ S.card := by
    apply Nat.le_of_mul_le_mul_right _ pb
    calc
      _ = (ℓ*B)*(D*L) := by ring
      _ ≤ (2*S.card)*(D*L) := by
        apply Nat.mul_le_mul_right
        unfold ℓ
        rw [Nat.add_mul,one_mul]
        have := Nat.div_mul_le_self S.card B
        omega
      _ = S.card*(2*D*L) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ large
  obtain ⟨F,T,d⟩ := split_exists pos size
  have many : F.card ≤ B :=
    Nat.le_of_mul_le_mul_right (d.total.trans (Nat.lt_mul_div_succ S.card pb).le) pl
  exact ⟨_,d.division pl pack pd wide many,fun _ => d.ordinary pk pl fat levels⟩

end Spatial

end Voronoi.Exponent
