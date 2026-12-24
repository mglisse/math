import Voronoi.Short.Parts
import Voronoi.Exponent.SeriesCodes

/-!
# Testing the common graph in diameter order
-/

namespace Voronoi.Short

open Finset Exponent Exponent.Count Nearest Budget Orders
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {α β γ ι κ : Type} {s t r d n m k b h q j a L : ℕ}
variable {f g l : ℕ → ℕ} {S : Sample R3 χ} {G : TestGraph S q} {N : R3}
variable {K H p ξ C c η δ M R : ℝ} {D : ℕ}

/-- With a common edge one can keep just the witnesses. The ambient
set of competitors is unchanged, so the exact-winner equations persist. -/
theorem keep_subseries {F : S.label → S.label → Prop} {U : Finset (Finset S.label)}
    {z : Finset S.label → ℝ} (sub : U ⊆ S.M) (part : Fin b → Finset (Finset S.label))
    (ne : ∃ x y, F x y)
    (pick : ∀ ⦃x y⦄, F x y → ∀ t, ∃ i ∈ part t, i ∈ U ∧ S.Hit i x y)
    (gaps : ∀ ⦃t u⦄, t < u → ∀ i ∈ part t, i ∈ U → ∀ j ∈ part u, j ∈ U →
       K*z i < z j) :
    ∃ A : Series (S.within U sub) z b K, (∀ t, A.part t ⊆ part t) ∧
      ∀ ⦃x y⦄, F x y → A.record x y := by
  let T := S.within U sub
  let f := fun t => (part t).filter fun i => i ∈ U
  have full (t) : (f t).Nonempty := by
    obtain ⟨x,y,h⟩ := ne
    obtain ⟨i,a,c,_⟩ := pick h t
    exact ⟨i,mem_filter.mpr ⟨a,c⟩⟩
  have k (t) : f t ⊆ T.M := fun _ h => (mem_filter.mp h).2
  let A : Series T z b K := ⟨f,k,full,fun _ _ lt i hi j hj =>
    gaps lt _ (mem_filter.mp hi).1 (k _ hi) _ (mem_filter.mp hj).1 (k _ hj)⟩
  refine ⟨A,fun _ => filter_subset _ _,?_⟩
  intro x y g t
  obtain ⟨i,a,c,h⟩ := pick g t
  exact ⟨i,mem_filter.mpr ⟨a,c⟩,c,h.left,h.right,h.ne⟩

theorem keep_series {F : S.label → S.label → Prop} {U : Finset (Finset S.label)}
    {z : Finset S.label → ℝ} (sub : U ⊆ S.M) (part : Fin b → Finset (Finset S.label))
    (ne : ∃ x y, F x y)
    (pick : ∀ ⦃x y⦄, F x y → ∀ t, ∃ i ∈ part t, i ∈ U ∧ S.Hit i x y)
    (gaps : ∀ ⦃t u⦄, t < u → ∀ i ∈ part t, i ∈ U → ∀ j ∈ part u, j ∈ U →
       K*z i < z j) :
    ∃ A : Series (S.within U sub) z b K, ∀ ⦃x y⦄, F x y → A.record x y := by
  obtain ⟨A,_,h⟩ := keep_subseries sub part ne pick gaps
  exact ⟨A,h⟩

/-- The diameter order alone controls the graph. The bounds on the
number and spacing of blocks may depend on P but neither on the input
size nor on q. We can therefore apply the test after choosing an axis
from the witnesses of the common graph. -/
def Repeated (P : Sample R3 χ → Prop) (cost : (ℕ → ℕ) → Prop := Slow) : Prop :=
  ∃ (K : ℝ) (b : ℕ) (f : ℕ → ℕ), cost f ∧
    ∀ q S, P S → ∀ A : Series S S.d b K, Sparse univ A.record q (f (levels S.n))

namespace Repeated
variable {Λ : (ℕ → ℕ) → Prop}

variable {P Q W : Sample R3 χ → Prop}

theorem count [Costs Λ] (test : Repeated P Λ) {a : ℕ}
    (leaf : Feasible a (fun _ S => P S ∧ OneBand S.M S.d) Λ)
    (sub : ∀ S, P S → ∀ U, ∀ h : U ⊆ S.M, P (S.within U h)) :
    Feasible a (fun _ => P) Λ := by
  obtain ⟨K,b,_,slow,t⟩ := test
  exact leaf.bands K b slow fun q S p =>
    ⟨S.d,S.positive_d,t q S p,fun _ h v => represents ⟨sub S p _ h,v⟩⟩

theorem mono (test : Repeated Q Λ) (h : ∀ S, P S → Q S) : Repeated P Λ := by
  obtain ⟨K,b,_,slow,t⟩ := test
  exact ⟨K,b,_,slow,fun q S p => t q S (h S p)⟩

theorem either [Costs Λ] (p : Repeated P Λ) (r : Repeated Q Λ) : Repeated (fun S => P S ∨ Q S) Λ := by
  obtain ⟨K,b,_,slow,t⟩ := p
  obtain ⟨R,k,_,small,u⟩ := r
  refine ⟨max K R,b+k,_,Costs.add slow small,?_⟩
  rintro q S (h|h) A
  · have m := Nat.le_add_right b k
    have g := le_max_left K R
    exact ((t q S h (A.take m g)).mono fun _ _ e => e.take m g).grow (Nat.le_add_right _ _)
  · have m := Nat.le_add_left k b
    have g := le_max_right K R
    exact ((u q S h (A.take m g)).mono fun _ _ e => e.take m g).grow (Nat.le_add_left _ _)

/-- Apply a fixed partition to the witnesses after the order is chosen.
Color each common pair by the word of parts witnessing it. -/
theorem partition [Costs Λ] (next : Repeated Q Λ) (m : ℕ)
    (plan : ∀ S, P S → ∃ (β : Type) (z : Finset S.label → β),
      (S.M.image z).card ≤ m ∧ ∀ i ∈ S.M, Q (S.piece z i)) :
    Repeated P Λ := by
  obtain ⟨K,b,f,slow,test⟩ := next
  let l := m*b+1
  refine ⟨K,l,_,Costs.mul (Costs.constant (m^l)) slow,?_⟩
  intro q S h A
  obtain ⟨β,z,sz,good⟩ := plan S h
  let B := S.M.image z
  let step (c : ↥B) (t : Fin l) (x y : S.label) :=
    ∃ i ∈ A.part t, S.Hit i x y ∧ z i = c.val
  have card : Fintype.card ↥B ≤ m := (Fintype.card_coe B).le.trans sz
  have many : Fintype.card ↥B*b < l := Nat.lt_succ_of_le (Nat.mul_le_mul_right _ card)
  refine Sparse.grow (Sparse.steps (l:=f (levels S.n)) step many ?_ ?_)
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left card _))
  · intro x y g t
    obtain ⟨i,hi,w⟩ := g t
    exact ⟨⟨_,mem_image_of_mem z w.mem⟩,i,hi,w,rfl⟩
  intro c u
  obtain ⟨i,hi,e⟩ := mem_image.mp c.property
  let U := fiber S.M z i
  have sub : U ⊆ S.M := fun _ h => (mem_fiber.mp h).1
  let F (x y : S.label) := A.record x y ∧ ∀ t, step c (u t) x y
  by_cases ne : ∃ x y, F x y
  case neg => exact Sparse.empty fun x y g => ne ⟨x,y,g⟩
  obtain ⟨D,r⟩ := keep_series (z:=S.d) (K:=K) sub (A.part ∘ u) ne (by
    intro x y g t
    obtain ⟨j,hj,w,d⟩ := g.2 t
    exact ⟨j,hj,mem_fiber.mpr ⟨w.mem,d.trans e.symm⟩,w⟩)
    (fun _ _ lt _ hj _ _ hk _ => A.gaps (u.strictMono lt) _ hj _ hk)
  exact (test q _ (good i hi) (D.take (Nat.le_succ _) le_rfl)).mono fun _ _ g =>
    (r g).take _ _

theorem classify [Costs Λ] (η : ℝ) (next : Repeated (fun S => P S ∧ Classified η S) Λ)
    (sub : ∀ S, P S → ∀ U, ∀ h : U ⊆ S.M, P (S.within U h)) : Repeated P Λ := by
  refine next.partition 16 ?_
  intro S s
  obtain ⟨β,z,sz,g⟩ := Feasible.classes S η
  exact ⟨β,z,sz,fun i hi => ⟨sub _ s _ (fun _ h => (mem_fiber.mp h).1),g i hi⟩⟩

end Repeated

end
end Voronoi.Short
