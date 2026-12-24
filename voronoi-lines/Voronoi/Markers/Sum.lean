import Voronoi.Markers.Events

/-!
# Paying once per pair and value of a parameter
-/

namespace Voronoi.Markers

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

open Rails Precision SpatialTree Portions ShortPairs Tables Beacons
variable {χ : Option ℕ}
variable {S : Sample R3 χ} {a t : Finset S.label → ℝ}
variable {A B : Finset ↥S.M} {i j k l : ↥S.M} {n m h K D : ℕ}
variable {b : ↥S.M → ℕ} {x y z : ↥S.M → S.label} {r : ↥S.M → ℤ}
variable {X : Finset R3} {f : SpatialTree.Levels X} {s u v : ↥S.M → Node f}
variable {U : Finset ((S.label × S.label) × Node f)}
variable {g : Frame R3} {o o' : Bool}

theorem place_iff {ι κ δ : Type} {T : Finset ι} {f : ι → δ} {w : ι → κ} {j : κ} {v : δ} :
    v ∈ places T f w j ↔ ∃ i ∈ T, w i = j ∧ f i = v := by
  simp only [Portions.places,mem_image,mem_filter,and_assoc]

variable {γ : Type} [DecidableEq γ] {d : ↥S.M → γ}

def bill (x y : ↥S.M → S.label) (d : ↥S.M → γ) (i : ↥S.M) := (edge x y i,d i)

def UnitCost (A : Finset ↥S.M) (d : ↥S.M → γ) (x y z : ↥S.M → S.label) (K : ℕ) :=
  ∀ B ⊆ A, ∀ v, (∀ i ∈ B, d i = v) → B.card ≤ K *
    ((B.image (edge x y)).card + ((B.image (edge x z)).card + (B.image (edge y z)).card))

theorem representatives {ι κ : Type} [DecidableEq κ] (A : Finset ι) (f : ι → κ) :
    ∃ B ⊆ A, Set.InjOn f (↑B : Set ι) ∧ (A.image f).card ≤ B.card := by
  choose u h using fun v : ↥(A.image f) => mem_image.mp v.property
  refine ⟨univ.image u,?_,?_,?_⟩
  · intro j hj
    obtain ⟨i,_,rfl⟩ := mem_image.mp hj
    exact (h i).1
  · intro i hi j hj e
    obtain ⟨i,_,rfl⟩ := mem_image.mp hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp hj
    exact congrArg u (Subtype.ext ((h i).2.symm.trans (e.trans (h j).2)))
  refine (card_le_card (t:=(univ.image u).image f) ?_).trans card_image_le
  intro v hv
  exact mem_image.mpr ⟨_,mem_image_of_mem u (mem_univ ⟨v,hv⟩),(h _).2⟩

theorem sum_pairs (A : Finset ↥S.M) (d : ↥S.M → γ)
    (x y : ↥S.M → S.label) (T : Finset γ) :
    ∑ v ∈ T, (Portions.read A d (edge x y) v).card ≤ (A.image (bill x y d)).card := by
  rw [← one_mul (A.image _).card]
  refine Portions.charge (s:=bill x y d) (p₀:=Prod.fst)
    (fun _ m => mem_image_of_mem _ m) (fun _ _ => rfl) ?_
  intro v _
  refine card_le_one.mpr ?_
  intro i hi j hj
  obtain ⟨i,_,a,rfl⟩ := place_iff.mp hi
  obtain ⟨j,_,c,rfl⟩ := place_iff.mp hj
  exact congrArg Prod.snd (a.trans c.symm)

theorem sum_all (w : UnitCost A d x y z K) (l : B ⊆ A) :
    B.card ≤ K * ((B.image (bill x y d)).card +
      ((B.image (bill x z d)).card + (B.image (bill y z d)).card)) := by
  let T := B.image d
  have e : B.card = ∑ v ∈ T, (part B d v).card := by
    have q := card_eq_sum_card_fiberwise (f:=d) (t:=T) fun i hi => mem_image_of_mem _ hi
    convert q using 1
    apply sum_congr rfl
    intro v _
    unfold part
    congr!
  rw [e]
  have z₀ := sum_le_sum (s:=T) fun v _ => w (part B d v)
    (fun _ h => l (part_iff.mp h).1) v fun _ h => (part_iff.mp h).2
  simp only [← mul_sum,sum_add_distrib] at z₀
  refine z₀.trans ?_
  exact Nat.mul_le_mul_left _ (Nat.add_le_add (sum_pairs B d x y T)
    (Nat.add_le_add (sum_pairs B d x z T) (sum_pairs B d y z T)))

end
end Voronoi.Markers
