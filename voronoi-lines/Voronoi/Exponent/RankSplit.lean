import Voronoi.Exponent.OrderedRule

/-!
# Shared rank splits for the two endpoints of a pair

Sort by real value and break ties by label. Use parent blocks of
consecutive ranks of length 2^(t+1). A label pays for just one
parent per level. In a block, every left value is at most every
right value, including across different recorded pairs.
-/

namespace Voronoi.Exponent.Rank

open Finset
open scoped Classical

variable {α : Type*} [LinearOrder α] {V : Finset α} {x y : α}
variable {h t i j : ℕ} {f : α → ℝ}

def key (f : α → ℝ) (x : α) := toLex (f x,x)

noncomputable def index (V : Finset α) (f : α → ℝ) (x : α) :=
  Ordered.rank (V.image (key f)) (key f x)

theorem index_bound (f : α → ℝ) (hx : x ∈ V) : index V f x < V.card :=
  (Ordered.rank_lt (mem_image_of_mem (key f) hx)).trans_le card_image_le

theorem monotone (hx : x ∈ V) (hy : y ∈ V) (lt : index V f x < index V f y) :
    f x ≤ f y := by
  have g := (Ordered.rank_order (mem_image_of_mem (key f) hx)
    (mem_image_of_mem (key f) hy)).mp lt
  exact (Prod.Lex.lt_iff.mp g).elim (fun h => h.le) (fun h => h.1.le)

theorem different (f : α → ℝ) (hx : x ∈ V) (hy : y ∈ V) (ne : x ≠ y) :
    index V f x ≠ index V f y := by
  intro eq
  have v := Ordered.rank_inj (S:=V.image (key f)) (mem_image_of_mem _ hx)
    (mem_image_of_mem _ hy) eq
  exact ne (congrArg Prod.snd (toLex.injective v))

def parent (i t : ℕ) := (t,i/2^(t+1))
def left (i t : ℕ) : Prop := (i/2^t)%2 = 0

theorem first_split (a : i < 2^h) (b : j < 2^h) (ne : i ≠ j) :
    ∃ t < h, parent i t = parent j t ∧ (left i t ↔ ¬ left j t) := by
  have existsEq : ∃ t : ℕ, i/2^t = j/2^t :=
    ⟨h,(Nat.div_eq_of_lt a).trans (Nat.div_eq_of_lt b).symm⟩
  let d := Nat.find existsEq
  have le : d ≤ h := Nat.find_min' existsEq
    ((Nat.div_eq_of_lt a).trans (Nat.div_eq_of_lt b).symm)
  have eq : i/2^d = j/2^d := Nat.find_spec existsEq
  have pos : 0 < d := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,pow_zero,Nat.div_one,Nat.div_one] at eq
    exact ne eq
  let t := d-1
  have prev := Nat.find_min existsEq (show t < d by unfold t; omega)
  change i/2^t ≠ j/2^t at prev
  rw [show d = t+1 by unfold t; omega] at eq
  refine ⟨t,by unfold t; omega,by rw [parent,parent,eq],?_⟩
  rw [pow_succ,← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul] at eq
  unfold left
  omega

theorem sides (same : parent i t = parent j t) (l : left i t) (r : ¬ left j t) : i < j := by
  have a : i/2^(t+1) = j/2^(t+1) := congrArg Prod.snd same
  rw [pow_succ,← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul] at a
  unfold left at l r
  have d : i/2^t < j/2^t := by omega
  by_contra! rev
  exact d.not_ge (Nat.div_le_div_right rev)

noncomputable def active (V : Finset α) (f : α → ℝ) (h : ℕ) (x : α) :=
  (range h).image (parent (index V f x))

theorem active_bound (V : Finset α) (f : α → ℝ) (h : ℕ) (x : α) :
    (active V f h x).card ≤ h := card_image_le.trans (card_range _).le

theorem common (V : Finset α) (f : α → ℝ) (size : V.card ≤ 2^h) (hx : x ∈ V) (hy : y ∈ V)
    (ne : x ≠ y) : ∃ v ∈ active V f h x, v ∈ active V f h y ∧
      (left (index V f x) v.1 ↔ ¬ left (index V f y) v.1) := by
  obtain ⟨t,ht,eq,a⟩ := first_split ((index_bound f hx).trans_le size)
    ((index_bound f hy).trans_le size) (different f hx hy ne)
  exact ⟨_,mem_image_of_mem (parent (index V f x)) (mem_range.mpr ht),
    eq.symm ▸ mem_image_of_mem (parent (index V f y)) (mem_range.mpr ht),a⟩

theorem ordered {v : ℕ × ℕ} (hx : x ∈ V) (hy : y ∈ V)
    (a : v ∈ active V f h x) (b : v ∈ active V f h y)
    (l : left (index V f x) v.1) (r : ¬ left (index V f y) v.1) : f x ≤ f y := by
  obtain ⟨u,_,e⟩ := mem_image.mp a
  obtain ⟨w,_,g⟩ := mem_image.mp b
  have hu : u = v.1 := congrArg Prod.fst e
  have hw : w = v.1 := congrArg Prod.fst g
  subst u w
  exact monotone hx hy (sides (e.trans g.symm) l r)

end Voronoi.Exponent.Rank
