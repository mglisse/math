import Voronoi.Levels.Omitted

/-!
# The total price of the selected points above listed minima
-/

namespace Voronoi.Levels

open Exponent Exponent.Nearest Arbitrary Set Filter Finset
open scoped Classical Topology

variable {α : Type} {L B : α → Site R3} {S T U V : Finset α}
variable {i j k l : α} {x y z p v o : R3} {t r s : ℝ} {a b d m n G : ℕ}

variable [Fintype α] {P : Finset R3} {A : Finset (R3 × R3)} {E : Finset ((R3 × R3) × α)}
  {a : R3 × R3}

def Shares (L : α → Site R3) (a : R3 × R3) (i j : α) :=
  Coincide L (winners L a.2) a.1 i j

theorem Ends.shared (h : Ends L P A) (lines : Distinct L)
    (ij : ∀ a ∈ A, Shares L a i j) : A.card ≤ 2*4 := by
  have g : (A.image Prod.fst).card ≤ 2 := by
    refine mixed_count (L:=L) (i:=i) (j:=j) lines ?_
    intro x m
    obtain ⟨a,u,rfl⟩ := mem_image.mp m
    have q := h.point _ u
    have e : Coincide L (winners L a.1) a.1 i j :=
      ⟨q.sub (ij _ u).left,q.sub (ij _ u).right,(ij _ u).ne,(ij _ u).eq⟩
    exact ⟨⟨fun z => q.two (z.mono q.sub),⟨i,repeat_mem.mpr ⟨j,e⟩⟩⟩,e⟩
  refine le_trans (b:=(A.image Prod.fst).card * 4) ?_ (Nat.mul_le_mul_right _ g)
  refine pay_image _ ?_
  intro x _
  refine h.pair _ (filter_subset _ _) x i j ?_
  intro a m
  refine ⟨(mem_filter.mp m).2,?_⟩
  rw [← (mem_filter.mp m).2]
  exact ij _ (mem_filter.mp m).1

def Member (L : α → Site R3) (a : R3 × R3) (i : α) :=
  i ∈ repeats L (winners L a.2) a.1

theorem Ends.few (h : Ends L P A) (lines : Distinct L)
    (poor : ∀ a ∈ A, ¬ Enough L a) :
    ∑ a ∈ A, mult L a.2 ≤ 32 * (Fintype.card α)^2 := by
  let V : Finset α := Finset.univ
  have q (a) (m : a ∈ A) : mult L a.2 ≤ 4 * (V.filter (Member L a)).card := by
    have e : V.filter (Member L a) = repeats L (winners L a.2) a.1 := by
      ext
      simp [V,Member]
    rw [e]
    have b := h.point _ m
    have t := b.three
    have s := repeat_single L (winners L a.2) a.1
    have n := poor _ m
    unfold Enough at n
    unfold mult at n t ⊢
    omega
  have g (i) (_ : i ∈ V) :
      (A.filter fun a => Member L a i).card ≤ V.card * (2*4) := by
    refine pay_flat (P:=fun a j => Shares L a i j) ?_ ?_
    · intro a m
      obtain ⟨j,q⟩ := repeat_mem.mp (mem_filter.mp m).2
      exact ⟨j,mem_univ _,q⟩
    intro j _
    apply Ends.shared (i:=i) (j:=j)
      (h.mono ((filter_subset _ _).trans (filter_subset _ _))) lines
    exact fun _ u => (mem_filter.mp u).2
  have cost := Finset.sum_le_sum q
  rw [← Finset.mul_sum,transpose] at cost
  exact cost.trans ((Nat.mul_le_mul_left 4 (sum_flat g)).trans_eq (by
    simp only [V,card_univ]
    ring))

theorem Ends.total (h : Ends L P A) (c : Allowance (Fintype.card α) d G)
    (lines : Distinct L) :
    ∑ a ∈ A, mult L a.2 ≤ d^2 * (G * (Fintype.card α)^2) := by
  rw [← Finset.sum_filter_add_sum_filter_not A (Enough L)]
  have g := many c (h.mono (filter_subset (Enough L) A)) (fun _ m => (mem_filter.mp m).2)
  have f := (h.mono (filter_subset (fun a => ¬ Enough L a) A)).few lines
    (fun _ m => (mem_filter.mp m).2)
  have sm : (Fintype.card α)^2 ≤ G * (Fintype.card α)^2 := by
    exact Nat.le_mul_of_pos_left _ c.one
  refine (Nat.add_le_add g (f.trans (Nat.mul_le_mul_left 32 sm))).trans ?_
  rw [← mul_assoc,← add_mul]
  exact Nat.mul_le_mul_right _ (by nlinarith only [c.base])

end Voronoi.Levels
