import Voronoi.Log.Sparsity
import Voronoi.Short.Slow

/-!
# Ranks and the two comparisons within a horizontal slice
-/

namespace Voronoi.Reach

open Finset Exponent Exponent.Count Log.Cut.Overlap Short
open scoped Classical
noncomputable section

variable {α β ι : Type} {s t r d n m k b h q j a l : ℕ}
variable {F G T : α → α → Prop} {left : α → Prop}
variable {L R : α → α} {x y u v w z c : α}

/-- Exceptions can be bounded for fixed data independently of the
list of layers. -/
def Usually {ι : Type} [Fintype ι] (k : ℕ) (P : ι → Prop) : Prop :=
  (univ.filter fun i => ¬ P i).card ≤ k

namespace Usually

variable [Fintype ι] {P Q : ι → Prop}

theorem imp (p : Usually k P) (f : ∀ i, P i → Q i) : Usually k Q :=
  by
    refine le_trans (card_le_card ?_) p
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _,mt (f i) (mem_filter.mp hi).2⟩

theorem and (p : Usually k P) (q : Usually n Q) :
    Usually (k+n) (fun i => P i ∧ Q i) := by
  refine le_trans (card_le_card ?_) ((card_union_le _ _).trans (Nat.add_le_add p q))
  intro i hi
  simp only [mem_filter] at hi
  obtain ⟨m,e⟩ := hi
  by_cases a : P i
  · exact mem_union_right _ (mem_filter.mpr ⟨m,fun b => e ⟨a,b⟩⟩)
  · exact mem_union_left _ (mem_filter.mpr ⟨m,a⟩)

theorem sub [Fintype β] {f : β → ι} (p : Usually k P) (i : Function.Injective f) :
    Usually k (fun j => P (f j)) := by
  unfold Usually
  rw [← card_image_of_injective _ i]
  refine le_trans (card_le_card ?_) p
  rintro _ a
  obtain ⟨j,h,rfl⟩ := mem_image.mp a
  exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩

theorem meet (p : Usually k P) {U : Finset ι} (big : k < U.card) :
    ∃ i ∈ U, P i := by
  by_contra! h
  exact big.not_ge ((card_le_card (show U ⊆ univ.filter (fun i => ¬ P i) from
    fun i hi => mem_filter.mpr ⟨mem_univ _,h i hi⟩)).trans p)

end Usually

/-- An order of line intersections at one height and the side on
which an actual chord passes each intermediate line. -/
structure Scene (α : Type) (h : ℕ) where
  r : α → ℕ
  cap : ∀ i, r i < 2^h
  inj : Function.Injective r
  side : α → α → α → Bool

namespace Scene

def check (o : Scene α h) (a b c d : α) : Prop :=
  (o.r a < o.r c → o.r c < o.r d → o.r d < o.r b → o.side a b c = o.side a b d) ∧
  (o.r a < o.r c → o.r c < o.r b → o.r b < o.r d → o.side a b c ≠ o.side c d b)

def rev (o : Scene α h) : Scene α h where
  r x := 2^h-1-o.r x
  cap x := by have := o.cap x; omega
  inj := by
    intro x y g
    apply o.inj
    dsimp only at g
    have := o.cap x
    have := o.cap y
    omega
  side a b := o.side b a

theorem rev_lt (o : Scene α h) : o.rev.r x < o.rev.r y ↔ o.r y < o.r x := by
  have := o.cap x
  have := o.cap y
  simp only [rev]
  omega

theorem rev_check (o : Scene α h) (a b c d : α) (f : o.check b a d c)
    (g : o.check d c b a) : o.rev.check a b c d := by
  simp only [check,rev_lt]
  exact ⟨fun ac cd db => (f.1 db cd ac).symm,fun ac cb bd => (g.2 bd cb ac).symm⟩

end Scene

def Checks (X : Fin b → Scene α h) (F : α → α → Prop) (k : ℕ) : Prop :=
  ∀ ⦃x y u v⦄, F x y → F u v → Usually k (fun i => (X i).check x y u v)

theorem Checks.rev {X : Fin b → Scene α h} (g : Checks X F k) :
    Checks (fun i => (X i).rev) (fun x y => F y x) (k+k) :=
  fun _ _ _ _ a c => ((g a c).and (g c a)).imp fun _ z => Scene.rev_check _ _ _ _ _ z.1 z.2

theorem Checks.reindex {X : Fin b → Scene α h} (g : Checks X F k) (t : Fin m ↪o Fin b) :
    Checks (X ∘ t) F k :=
  fun _ _ _ _ a c => (g a c).sub t.injective

theorem Usually.all [Fintype ι] {U : Finset α} {P : α → ι → Prop}
    (cap : U.card ≤ m) (p : ∀ x ∈ U, Usually k (P x)) :
    Usually (m*k) (fun i => ∀ x ∈ U, P x i) := by
  let W (x : α) := univ.filter (fun i => ¬ P x i)
  have size := Storage.union_card_le U W p
  refine le_trans (card_le_card ?_) (size.trans (Nat.mul_le_mul_right _ cap))
  intro i hi
  simp only [mem_filter] at hi
  by_contra e
  exact hi.2 (fun x hx => by
    by_contra d
    exact e (mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨mem_univ _,d⟩⟩))

theorem left_small [Fintype α] [DecidableEq α]
    (lr : ∀ ⦃x y⦄, F x y → left x ∧ ¬left y)
    (bound : ∀ x, (univ.filter (F x)).card ≤ m) : Sparse univ F q m :=
  Sparse.one_end lr (fun x => univ.filter (F x)) bound id
    (fun _ y e => ⟨y,mem_filter.mpr ⟨mem_univ _,e⟩,rfl⟩)

theorem right_small [Fintype α] [DecidableEq α]
    (lr : ∀ ⦃x y⦄, F x y → left x ∧ ¬left y)
    (bound : ∀ y, (univ.filter fun x => F x y).card ≤ m) : Sparse univ F q m :=
  (left_small (F:=fun y x => F x y) (left:=fun x => ¬left x)
    (fun _ _ g => ⟨(lr g).2,not_not.mpr (lr g).1⟩) bound).symm

end
end Voronoi.Reach
