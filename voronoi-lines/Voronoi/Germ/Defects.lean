import Voronoi.Germ.Facts

/-!
# Only boundedly many points can obstruct a prescribed test
-/

namespace Voronoi.Germ

open Finset Exponent Exponent.Nearest Arbitrary Set Filter
open scoped Classical Topology ContDiff
noncomputable section

variable {α : Type} {L B : α → Site R3} {S T U V : Finset α}
variable {i j k l : α} {x y z p v w e : R3} {t r s : ℝ} {a b d m n G : ℕ}

/-- The uniform constant for isolated four-line equalities. -/
def Few (d : ℕ) :=
  ∀ {α : Type} [Nonempty α] (L : α → Site R3) (T : Finset α),
    T.card = 4 → Taggable d (ties L T)

theorem few : ∃ d : ℕ, 1 ≤ d ∧ Few d := by
  obtain ⟨d,p,g⟩ := tie_tags 4
  refine ⟨d,p,?_⟩
  intro α _ L T e
  obtain ⟨f,u⟩ := g L
  exact ⟨f T,fun x y b _ => u T e.le x y b⟩

variable [Fintype α] {A : Finset R3}

def Fault (L : α → Site R3) (S : Finset α) (x : R3) :=
  (∃ i ∈ S, ∃ j ∈ S, Mixed L x ∧ Coincide L (winners L x) x i j) ∨
    ∃ U ⊆ S, U.card = 4 ∧ x ∈ ties L U ∧ Isolated (ties L U) x

def PairWitness (L : α → Site R3) (x : R3) (a : α × α) :=
  Mixed L x ∧ Coincide L (winners L x) x a.1 a.2

omit [Fintype α] in
def QuartetWitness (L : α → Site R3) (x : R3) (U : Finset α) :=
  U.card = 4 ∧ x ∈ ties L U ∧ Isolated (ties L U) x

theorem repeated_cost (l : Distinct L)
    (h : ∀ x ∈ A, ∃ i ∈ S, ∃ j ∈ S, Mixed L x ∧ Coincide L (winners L x) x i j) :
    A.card ≤ S.card^2*2 := by
  rw [sq,← card_product]
  refine pay_flat (P:=PairWitness L) ?_ ?_
  · intro x m
    obtain ⟨i,u,j,v,c⟩ := h x m
    exact ⟨(i,j),mem_product.mpr ⟨u,v⟩,c⟩
  · intro a _
    exact mixed_count (i:=a.1) (j:=a.2) l (fun _ m => (mem_filter.mp m).2)

def cost (d s : ℕ) := s^2*2 + 2^s*d

theorem fault_count [Nonempty α] (l : Distinct L) (c : Few d)
    (h : ∀ x ∈ A, Fault L S x) : A.card ≤ cost d S.card := by
  refine split_count (Q:=fun x =>
    ∃ U ⊆ S, U.card = 4 ∧ x ∈ ties L U ∧ Isolated (ties L U) x)
    (P:=fun x => ∃ i ∈ S, ∃ j ∈ S, Mixed L x ∧ Coincide L (winners L x) x i j)
    h (fun _ _ => repeated_cost l) ?_
  intro B _ g
  rw [← card_powerset]
  refine pay_flat (P:=QuartetWitness L) ?_ ?_
  · intro x m
    obtain ⟨U,u,f⟩ := g x m
    exact ⟨U,mem_powerset.mpr u,f⟩
  intro U _
  by_cases a : U.card = 4
  · exact Isolated.card_le (c L U a) (fun _ m => (mem_filter.mp m).2.2)
  · have eq : B.filter (fun x => QuartetWitness L x U) = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun _ m => a (mem_filter.mp m).2.1
    rw [eq,Finset.card_empty]
    exact Nat.zero_le _

theorem faults [Nonempty α] (l : Distinct L) (c : Few d) (S : Finset α) :
    ∃ B : Finset R3, B.card ≤ cost d S.card ∧ ∀ x, Fault L S x → x ∈ B := by
  have t := finite_by_card (W:={x | Fault L S x}) (fun _ g => fault_count l c (fun _ m => g m))
  exact ⟨t.toFinset,fault_count l c (fun _ m => t.mem_toFinset.mp m),
    fun _ m => t.mem_toFinset.mpr m⟩

variable {W : Finset α}

theorem Record.clears (h : Record L V x W) (sub : S ⊆ V) (clear : ¬ Fault L S x)
    (a : i ∈ S) (b : j ∈ S) (ne : i ≠ j) (u : i ∈ W) (v : j ∈ W)
    (two : ∀ l ∈ S, l ∈ W → l = i ∨ l = j) :
    Exposed L (S ∩ winners L x) x i j := by
  obtain ⟨_,_,p,r,_⟩ := h.basic
  have d : ¬ Common L (winners L x) x := fun z => r _ u _ v ne (z _ (p u) _ (p v))
  refine (h.test (Finset.inter_subset_inter sub (Finset.Subset.refl _))
    (mem_inter.mpr ⟨a,p u⟩) (mem_inter.mpr ⟨b,p v⟩)
    ne u v (fun _ m => two _ (mem_inter.mp m).1)).resolve_right ?_
  rintro (f|⟨U,s,z⟩)
  · apply f
    intro k mk l ml kl e
    obtain ⟨a',b'⟩ := mem_inter.mp mk
    obtain ⟨u',v'⟩ := mem_inter.mp ml
    have q : Coincide L (winners L x) x k l := ⟨b',v',kl,e⟩
    exact clear (.inl ⟨k,a',l,u',⟨d,⟨k,repeat_mem.mpr ⟨l,q⟩⟩⟩,q⟩)
  · exact clear (.inr ⟨U,s.trans inter_subset_left,z⟩)

end
end Voronoi.Germ
