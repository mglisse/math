import Voronoi.Arbitrary.Sampling

/-!
# Retaining a single exception and the expected number of persistent labels
-/

namespace Voronoi.Germ

open Finset Exponent Exponent.Nearest Arbitrary Set Filter
open scoped Classical Topology ContDiff
noncomputable section

variable {α : Type} {L B : α → Site R3} {S T U V : Finset α}
variable {i j k l : α} {x y z p v w e : R3} {t r s : ℝ} {a b d m n G : ℕ}

open Arbitrary.Draw

variable {C : Finset (α → Color b)}

theorem exact_chance (i : α) (h : ∀ f ∈ C, ∀ c, Grid.setAt f i c ∈ C) :
    (C.filter fun f => Keep (f i)).card * width b = C.card * 7 := by
  apply (conditional i h).antisymm
  let g (z : (α → Color b) × Fin 7) := (Grid.setAt z.1 i (paint b z.2),z.1 i)
  have f : Function.Injective g := by
    rintro ⟨x,a⟩ ⟨y,d⟩ eq
    obtain ⟨u,v⟩ := Prod.mk.inj eq
    refine Prod.ext (funext fun j => ?_) (paint_inj (b:=b) ?_)
    · by_cases s : i = j
      · subst j
        exact v
      · simpa [Grid.setAt,s] using congrFun u j
    · simpa [Grid.setAt] using congrFun u i
  have maps : Set.MapsTo g ((C ×ˢ Finset.univ :
      Finset ((α → Color b) × Fin 7)) : Set ((α → Color b) × Fin 7))
      (((C.filter fun f => Keep (f i)) ×ˢ Finset.univ :
        Finset ((α → Color b) × Color b)) : Set ((α → Color b) × Color b)) := by
    rintro ⟨x,a⟩ m
    refine mem_product.mpr ⟨mem_filter.mpr ⟨h _ (mem_product.mp m).1 _,?_⟩,mem_univ _⟩
    simp only [g,Grid.setAt,if_true]
    exact keep_paint b a
  simpa only [card_product,card_univ,Fintype.card_fin] using
    Finset.card_le_card_of_injOn _ maps f.injOn

theorem expectation (T : Finset α) (h : ∀ i ∈ T, ∀ f ∈ C, ∀ c, Grid.setAt f i c ∈ C) :
    (∑ f ∈ C, (kept T f).card) * width b = T.card * (C.card*7) := by
  have u := weighted T C (fun _ => 1)
  simp only [mul_one,sum_const,smul_eq_mul] at u
  rw [u,sum_mul]
  exact (Finset.sum_congr rfl fun i m => exact_chance i (h i m)).trans
    (by rw [sum_const,smul_eq_mul])

variable [Fintype α]

def alone (T : Finset α) (b : ℕ) :=
  (all α b).filter fun f => (kept T f).card = 1

omit [Fintype α] in
def selected (T : Finset α) (i : α) (f : α → Color b) := kept T f = {i}

theorem single_chance (l : b ≤ T.card) (m : T.card < 2*b) :
    (all α b).card ≤ 78*(alone T b).card := by
  have bound (i) (mi : i ∈ T) :
      (all α b).card ≤ 2*((all α b).filter (selected T i)).card*width b := by
    have e := prescribe (b:=b) (T:=T) (S:={i}) (P:=selected T i) m (singleton_subset_iff.mpr mi) (fun _ => 0)
      (fun _ p => p.1)
    simpa only [Finset.card_singleton,pow_one] using e
  have low := Finset.sum_le_sum bound
  rw [sum_const,smul_eq_mul,← Finset.sum_mul,← Finset.mul_sum,transpose] at low
  have high : (∑ f ∈ all α b, (T.filter fun i => selected T i f).card) ≤ (alone T b).card := by
    have f (f : α → Color b) (_ : f ∈ all α b) :
        (T.filter fun i => selected T i f).card ≤ if (kept T f).card = 1 then 1 else 0 := by
      split_ifs with a
      · refine Finset.card_le_one.mpr ?_
        intro i mi j mj
        exact Finset.singleton_inj.mp ((mem_filter.mp mi).2.symm.trans (mem_filter.mp mj).2)
      · have n : T.filter (fun i => selected T i f) = ∅ := by
          refine Finset.eq_empty_iff_forall_notMem.mpr fun i mi => a ?_
          have eq : kept T f = {i} := (mem_filter.mp mi).2
          rw [eq,Finset.card_singleton]
        rw [n,Finset.card_empty]
    simpa only [sum_boole,Nat.cast_id,alone] using Finset.sum_le_sum f
  apply Nat.le_of_mul_le_mul_left _ (show 0 < b by omega)
  calc
    _ ≤ T.card * (all α b).card := Nat.mul_le_mul_right _ l
    _ ≤ _ := low
    _ ≤ 2*(alone T b).card*(39*b) := Nat.mul_le_mul (Nat.mul_le_mul_left _ high)
      (by unfold width; omega)
    _ = _ := by ring

theorem independent (d : Disjoint T S) :
    (∑ f ∈ alone T b, (kept S f).card) * width b = S.card * ((alone T b).card*7) := by
  refine expectation S ?_
  intro i mi f m u
  have h : kept T (Grid.setAt f i u) = kept T f := by
    ext j
    simp only [mem_kept]
    by_cases q : i = j
    · subst j
      simp [Finset.disjoint_right.mp d mi]
    · simp [Grid.setAt,q]
  exact mem_filter.mpr ⟨mem_univ _,by rw [h]; exact (mem_filter.mp m).2⟩

end
end Voronoi.Germ
