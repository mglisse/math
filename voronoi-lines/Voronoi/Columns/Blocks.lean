import Voronoi.Columns.Growth

/-!
# Full blocks of rows in a two-column table
-/

namespace Voronoi.Columns

open Finset
open scoped Classical
noncomputable section

variable {α : Type} {S T : Finset α} {F G : ℕ → Finset α}
variable {a c : α} {m n h i j k l b r s t u v p q x y d A B : ℕ}

variable {f g : ℕ → α}

structure Word (s n : ℕ) (S : Finset α) (f : ℕ → α) : Prop where
  mem : ∀ i < n, f i ∈ S
  cuts : ∀ a ∈ S, ∀ c ∈ S, a ≠ c → ∃ D : Finset ℕ, D.card ≤ s ∧
    ∀ i < n, f i = a → ∀ j < n, f j = c →
      ∃ z ∈ D, min i j ≤ z ∧ z ≤ max i j

def Few (n B : ℕ) (f g : ℕ → α) :=
  ∀ a c, ((range n).filter fun i => f i = a ∧ g i = c).card ≤ B

def block (t : ℕ) (f : ℕ → α) := merge t (fun i => {f i})

theorem Word.charge (w : Word s n S f) (e : b*t ≤ n) (v : Budget s b A p) :
    mass b (block t f) ≤ A*S.card + b*p := by
  have cov : Covers (b*t) S (fun i => {f i}) := by
    intro i hi
    exact singleton_subset_iff.mpr (w.mem i (hi.trans_le e))
  have m : Marked s (b*t) S (fun i => {f i}) := by
    intro a u c z ne
    obtain ⟨D,l,h⟩ := w.cuts a u c z ne
    refine ⟨D,l,?_⟩
    intro i hi mi j hj mj
    exact h i (hi.trans_le e) (mem_singleton.mp mi).symm j (hj.trans_le e)
      (mem_singleton.mp mj).symm
  exact v S _ cov.merge m.merge

theorem Few.count (l : Few n B f g) {U : Finset ℕ} (e : U ⊆ range n)
    (u : ∀ i ∈ U, f i ∈ S) (v : ∀ i ∈ U, g i ∈ T) :
    U.card ≤ B*(S.card*T.card) := by
  rw [← card_product]
  apply card_le_mul_card_image_of_maps_to (f:=fun i => (f i,g i))
    (fun i mi => mem_product.mpr ⟨u i mi,v i mi⟩)
  rintro ⟨a,c⟩ _
  refine (card_le_card ?_).trans (l a c)
  intro i mi
  obtain ⟨m,h⟩ := mem_filter.mp mi
  exact mem_filter.mpr ⟨e m,Prod.mk.inj h⟩

theorem Few.total (l : Few n B f g) (u : Word s n S f) (v : Word s n S g) :
    n ≤ B*S.card^2 := by
  rw [pow_two]
  simpa only [card_range] using l.count (Subset.refl (range n))
    (fun i m => u.mem i (mem_range.mp m)) (fun i m => v.mem i (mem_range.mp m))

theorem Few.full (l : Few n B f g) (e : (k+1)*t ≤ n) :
    t ≤ B*((block t f k).card*(block t g k).card) := by
  have sub : Ico (k*t) ((k+1)*t) ⊆ range n :=
    fun _ m => mem_range.mpr ((mem_Ico.mp m).2.trans_le e)
  have incl (f : ℕ → α) (i) (m : i ∈ Ico (k*t) ((k+1)*t)) :
      f i ∈ block t f k :=
    mem_merge.mpr ⟨i,(mem_Ico.mp m).1,(mem_Ico.mp m).2,mem_singleton_self _⟩
  have h := l.count sub (incl f) (incl g)
  rw [Nat.card_Ico,Nat.succ_mul,Nat.add_sub_cancel_left] at h
  exact h

theorem Few.many (l : Few n B f g) (e : b*t ≤ n) (w : B*(2*p)^2 < t) :
    b*(2*p+1) ≤ mass b (block t f) + mass b (block t g) := by
  have h (k) (m : k ∈ range b) :
      2*p+1 ≤ (block t f k).card + (block t g k).card := by
    by_contra! h
    have low := l.full ((right_end (mem_range.mp m) t).trans e)
    have high := Nat.mul_le_mul_left B (Nat.mul_le_mul
      (show (block t f k).card ≤ 2*p by omega) (show (block t g k).card ≤ 2*p by omega))
    rw [← pow_two] at high
    exact (low.trans high).not_gt w
  simpa only [sum_const,card_range,smul_eq_mul,sum_add_distrib] using sum_le_sum h

end
end Voronoi.Columns
