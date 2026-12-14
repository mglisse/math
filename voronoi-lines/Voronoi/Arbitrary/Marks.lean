import Voronoi.Arbitrary.Mixed

/-!
# The finite list charged at points of high multiplicity
-/

namespace Voronoi.Arbitrary

open Exponent Exponent.Nearest Set Filter Finset
open scoped Classical Topology

variable {α : Type} {L B : α → Site R3} {S T U V : Finset α}
variable {i j k l : α} {x y z p v : R3} {t r s : ℝ} {a b d m n G : ℕ}

variable [Fintype α] {A : Finset R3}

theorem zero_count (d : Distinct L)
    (h : ∀ x ∈ A, ZeroTie L x ∧ Coincide L (winners L x) x i j) : A.card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro x hx y hy
  obtain ⟨z,a⟩ := h x hx
  obtain ⟨w,b⟩ := h y hy
  exact shared_unique (d i j a.ne _ a.eq) (z.on a.left) (z.on a.right)
    (w.on b.left) (w.on b.right)

theorem mark_count (d : Distinct L)
    (h : ∀ x ∈ A, Mark L x ∧ Coincide L (winners L x) x i j) : A.card ≤ 3 := by
  have g : (A.filter (ZeroTie L)).card ≤ 1 := by
    refine zero_count (i:=i) (j:=j) d ?_
    intro x m
    obtain ⟨a,b⟩ := mem_filter.mp m
    exact ⟨b,(h x a).2⟩
  have p : (A.filter fun x => ¬ ZeroTie L x).card ≤ 2 := by
    refine mixed_count (i:=i) (j:=j) d ?_
    intro x m
    obtain ⟨a,b⟩ := mem_filter.mp m
    exact ⟨(h x a).1.resolve_left b,(h x a).2⟩
  rw [← card_filter_add_card_filter_not (s:=A) (ZeroTie L)]
  exact Nat.add_le_add g p

def paired (L : α → Site R3) (x : R3) (i : α) := i ∈ repeated L x

theorem mark_weight (d : Distinct L) (h : ∀ x ∈ A, Mark L x) :
    ∑ x ∈ A, loadAt L x ≤ 3 * (Fintype.card α)^2 := by
  let P := paired L
  have eq (x) : loadAt L x = (Finset.univ.filter (P x)).card := by
    unfold loadAt
    congr 1
    ext i
    simp [P,paired]
  have g (i) (_ : i ∈ Finset.univ) : (A.filter fun x => P x i).card ≤ Fintype.card α * 3 := by
    let B := A.filter fun x => P x i
    let Q (x : R3) (j : α) := Coincide L (winners L x) x i j
    rw [← card_univ]
    refine pay_flat (A:=B) (P:=Q) ?_ ?_
    · intro x m
      obtain ⟨j,e⟩ := repeat_mem.mp (mem_filter.mp m).2
      exact ⟨j,mem_univ _,e⟩
    · intro j _
      refine mark_count (i:=i) (j:=j) d ?_
      intro x m
      obtain ⟨a,b⟩ := mem_filter.mp m
      exact ⟨h x (mem_filter.mp a).1,b⟩
  simp_rw [eq]
  rw [transpose]
  exact (sum_flat g).trans_eq (by rw [card_univ]; ring)

theorem mark_list (d : Distinct L) :
    ∃ A : Finset R3, (A : Set R3) = {x | Mark L x} ∧
      ∑ x ∈ A, loadAt L x ≤ 3 * (Fintype.card α)^2 :=
  list_by_mass (fun _ h => (show Mark L _ from h).positive)
    (fun _ g => mark_weight d (fun _ m => g m))

/-- The points needing a local count, including mixed continuing centers. -/
def Listed (L : α → Site R3) (x : R3) := Bad L x ∨ Mark L x

noncomputable def weight (L : α → Site R3) (x : R3) :=
  if Bad L x then mult L x else loadAt L x

theorem Listed.positive (h : Listed L x) : 0 < weight L x := by
  unfold weight
  split_ifs with b
  · exact lt_of_lt_of_le (by decide) b.1.three
  · exact (h.resolve_left b).positive

theorem listed_weight (c : Allowance (Fintype.card α) d G) (dist : Distinct L)
    (h : ∀ x ∈ A, Listed L x) : ∑ x ∈ A, weight L x ≤ d^2 * transferCost (Fintype.card α) G := by
  let B := A.filter (Bad L)
  let M := A.filter fun x => ¬ Bad L x
  have b : ∑ x ∈ B, weight L x ≤ d * transferCost (Fintype.card α) G := by
    have e : ∑ x ∈ B, weight L x = ∑ x ∈ B, mult L x :=
      sum_congr rfl fun _ m => if_pos (mem_filter.mp m).2
    exact e.le.trans (bad_weight c (fun _ m => (mem_filter.mp m).2))
  have g : ∑ x ∈ M, weight L x ≤ 3 * (Fintype.card α)^2 := by
    have e : ∑ x ∈ M, weight L x = ∑ x ∈ M, loadAt L x :=
      sum_congr rfl fun _ m => if_neg (mem_filter.mp m).2
    exact e.le.trans (mark_weight dist (fun x m =>
      (h x (mem_filter.mp m).1).resolve_left (mem_filter.mp m).2))
  rw [← Finset.sum_filter_add_sum_filter_not A (Bad L)]
  refine (Nat.add_le_add b (g.trans (Nat.mul_le_mul_left 3 c.square))).trans ?_
  rw [← add_mul]
  have l : d + 3 ≤ d^2 := by nlinarith only [c.base]
  exact Nat.mul_le_mul_right _ l

theorem listed (c : Allowance (Fintype.card α) d G) (dist : Distinct L) :
    ∃ A : Finset R3, (A : Set R3) = {x | Listed L x} ∧
      ∑ x ∈ A, weight L x ≤ d^2 * transferCost (Fintype.card α) G :=
  list_by_mass (fun _ h => (show Listed L _ from h).positive)
    (fun _ g => listed_weight c dist (fun _ m => g m))

theorem Mixed.poor (h : Mixed L x) (q : ¬ Rich L (winners L x) x) :
    mult L x ≤ 3*loadAt L x := by
  have g := repeat_single L (winners L x) x
  have u := card_pos.mpr h.2
  unfold Rich at q
  unfold mult loadAt repeated
  unfold repeated at u
  omega

theorem Mark.poor (h : Mark L x) (q : ¬ Rich L (winners L x) x) :
    mult L x ≤ 3*loadAt L x := by
  rcases h with z|m
  · rw [z.count]; omega
  · exact m.poor q

omit [Fintype α] in
theorem single_all (h : Separate L T x) : singles L T x = T :=
  Finset.filter_true_of_mem fun i m j v => h i m j v

omit [Fintype α] in
theorem rich_of_sep (h : Separate L T x) (n : 3 ≤ T.card) : Rich L T x := by
  unfold Rich
  rw [single_all h]
  omega

theorem unlisted (h : ¬ Listed L x) (size : 3 ≤ mult L x) :
    Common L (winners L x) x ∨
    Separate L (winners L x) x ∧ Continues L (winners L x) x := by
  by_cases a : Common L (winners L x) x
  · exact .inl a
  have s : Separate L (winners L x) x := by
    by_contra e
    exact h (.inr (.inr ⟨a,repeat_exists.mpr e⟩))
  exact .inr ⟨s,by_contra fun e => h (.inl ⟨rich_of_sep s size,e⟩)⟩

end Voronoi.Arbitrary
