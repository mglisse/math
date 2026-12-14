import Voronoi.Exponent.Rule

/-!
# A spatial hierarchy and its per-pair rule

Occurrences are any subset of the original marks. Only their keys
in the parent enter the distant-witness condition.
-/

namespace Voronoi.Exponent.Spatial

open Finset
open scoped Classical

variable {E ι : Type*} [MetricSpace E] {S : Finset E} {A : Finset ι}
variable {M D D' h B L R : ℕ} {K : ℝ} {p : Hierarchy ι E B L}

def Valid (p : Hierarchy ι E B L) (K : ℝ) (R : ℕ) : Prop :=
  ∀ U ⊆ p.S, DivisionAt U (p.split U) K B L R

theorem hierarchy (key : ι → E) (mem : ∀ i, key i ∈ S)
    (size : S.card ≤ M) (pack : Packing E 1 D) (pd : 0 < D)
    (pk : 0 ≤ K) (fat : Packing E (2*(K+1)) D')
    (levels : gapFactor M*(2*(K+1)) ≤ 2^h)
    (pb : 0 < B) (large : 2*D*L ≤ B) :
    ∃ p : Hierarchy ι E (B+1) L, p.S = S ∧ p.key = key ∧ Valid p K (h*D'+2) := by
  have some (U : Finset E) : ∃ F, U ⊆ S → DivisionAt U F K (B+1) L (h*D'+2) := by
    by_cases sub : U ⊆ S
    · obtain ⟨F,v⟩ := division_exists ((card_le_card sub).trans size) pack pd pk fat levels pb large
      exact ⟨F,fun _ => v⟩
    · exact ⟨∅,fun e => (sub e).elim⟩
  choose split d using some
  exact ⟨⟨S,key,mem,split,fun U sub => (d U sub).toDivision⟩,rfl,rfl,d⟩

noncomputable def rule (v : Valid p K R) (A : Finset ι) : Rule p A R where
  interior U V := Far (occupied p A U) V K
  ordinary U sub := by
    refine le_trans (card_le_card ?_) ((v U sub).ordinary (occupied p A U))
    intro V hv
    obtain ⟨c,b,⟨x,hx⟩,fail⟩ := mem_filter.mp hv
    obtain ⟨a,xv⟩ := mem_occupied.mp hx
    exact mem_filter.mpr ⟨c,b,⟨x,mem_occupied.mpr
      ⟨a,(p.div U sub).inside _ c xv⟩,xv⟩,fail⟩

variable {b d : ℕ} {i j : ι}

/-- The direction in which radii shrink is the direction of
increasing depth. -/
noncomputable def lower (p : Hierarchy ι E B L) (K : ℝ) (i : ι) (t : ℕ) :=
  K*width (p.node (t+1) i)

noncomputable def upper (p : Hierarchy ι E B L) (i : ι) (t : ℕ) :=
  width (p.node t i)

theorem separated {t u : ℕ} (p : Hierarchy ι E B L) (i : ι) (pk : 0 ≤ K) (lt : t < u) :
    K*upper p i u ≤ lower p K i t :=
  mul_le_mul_of_nonneg_left (monotone (p.nested lt i)) pk

theorem core {t : ℕ} (p : Hierarchy ι E B L) (i : ι)
    (pk : 0 ≤ K) (lt : t < d) {x y : E} (hx : x ∈ p.node d i) (hy : y ∈ p.node d i) :
    K*dist x y ≤ lower p K i t :=
  mul_le_mul_of_nonneg_left ((dist_le hx hy).trans (monotone (p.nested lt i))) pk

/-- At each listed depth, any occurrence reaching the same stopping
node can use the same reference x and the same two radii. -/
theorem witness (v : Valid p K R) (height : p.S.card ≤ L^h)
    (stop : (rule v A).stop b h j = d) (same : p.node d i = p.node d j)
    (big : 1 < (p.node d i).card) {x : E} (hx : x ∈ p.node d i)
    {t : ℕ} (ht : t ∈ (rule v A).history d i) :
    t < d ∧ 0 < upper p i (t+1) ∧
      ∃ k ∈ A, p.key k ∈ p.node t i ∧ lower p K i t ≤ dist (p.key k) x ∧
        dist (p.key k) x ≤ upper p i t := by
  subst d
  rw [same] at big
  rw [(rule v A).common same] at ht
  obtain ⟨lt,hit⟩ := ((rule v A).early height big).2 t ht
  change Far (occupied p A (p.node t j)) (p.node (t+1) j) K at hit
  rw [← p.earlier lt.le same,← p.earlier lt same] at hit
  obtain ⟨z,hz,g⟩ := hit
  obtain ⟨⟨k,hk,rfl⟩,h⟩ := mem_occupied.mp hz
  rw [← same] at big
  exact ⟨lt,positive (p.large_before big lt),k,hk,h,g _ (p.nested lt i hx),
    dist_le h (p.nested lt.le i hx)⟩

end Voronoi.Exponent.Spatial
