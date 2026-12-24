import Voronoi.Tables.Data

/-!
# Choosing the largest radius on each short-pair record
-/

namespace Voronoi.Tables

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

open Rails Precision SpatialTree Portions
variable {χ : Option ℕ}
variable {S : Sample R3 χ} {a t : Finset S.label → ℝ}
variable {A B : Finset ↥S.M} {i j k l : ↥S.M} {n m K D : ℕ}
variable {b : ↥S.M → ℕ} {x y z : ↥S.M → S.label} {R : ↥S.M → ℝ}
variable {X : Finset R3} {f : SpatialTree.Levels X} {s u v : ↥S.M → Node f}
variable {U : Finset ((S.label × S.label) × Node f)}

def Coherent (A : Finset ↥S.M) (x y : ↥S.M → S.label) (s : ↥S.M → Node f)
    (R : ↥S.M → ℝ) :=
  ∀ i ∈ A, ∀ j ∈ A, record x y s i = record x y s j → R i = R j

theorem anchor (p : Side S a t A n b x y z) (q : Placed S t A s) :
    ∃ R, Coherent A x y s R ∧ Reading S a t A n b x y s R := by
  let V := fun i => A.filter fun j => record x y s j = record x y s i
  have full (i) (hi : i ∈ A) : i ∈ V i := mem_filter.mpr ⟨hi,rfl⟩
  have valid (i) (hi : i ∈ A) : ∃ v ∈ V i, ∀ j ∈ V i, S.r j.val ≤ S.r v.val :=
    (V i).exists_max_image (fun k => S.r k.val) ⟨i,full i hi⟩
  have pick (i) : ∃ j, i ∈ A → j ∈ V i ∧ ∀ k ∈ V i, S.r k.val ≤ S.r j.val := by
    by_cases h : i ∈ A
    · obtain ⟨v,m,l⟩ := valid i h
      exact ⟨v,fun _ => ⟨m,l⟩⟩
    exact ⟨i,fun b => (h b).elim⟩
  choose v u using pick
  have mem i h := (u i h).1
  have mx i h := (u i h).2
  refine ⟨fun i => S.r (v i).val,?_,?_⟩
  · intro i hi j hj e
    have d : V i = V j := by unfold V; rw [e]
    exact le_antisymm (mx j hj _ (d ▸ mem i hi)) (mx i hi _ (d.symm ▸ mem j hj))
  intro i hi
  have a₀ : Seen S a t i.val (x i) (y i) (power n (b i)) (s i).center (s i).radius :=
    ⟨(p.both _ hi).toThin,q _ hi⟩
  refine ⟨a₀,mx i hi _ (full i hi),?_⟩
  obtain ⟨hj,e⟩ := mem_filter.mp (mem i hi)
  obtain ⟨r,l,u⟩ := key.mp e
  have c : Seen S a t (v i).val (x i) (y i) (power n (b (v i))) (s i).center (s i).radius := by
    rw [← r,← l,← u]
    exact ⟨(p.both _ hj).toThin,q _ hj⟩
  exact a₀.radius c (p.same _ hi _ hj r)

theorem location (v : Coherent A x y s R) (w : Reading S a t A n b x y s R) :
    Scopes.Address A (record x y s) f.toGrid (fun i => (s i).center) (fun i => (s i).radius) R := by
  refine ⟨fun i _ => (s i).inside,fun i _ => f.grow (Nat.zero_le (s i).height),
    fun i a => (w i a).positive,?_⟩
  intro i hi j hj e
  have d := (key.mp e).2.2
  exact ⟨congrArg Node.center d,congrArg Node.radius d,v i hi j hj e⟩

end
end Voronoi.Tables
