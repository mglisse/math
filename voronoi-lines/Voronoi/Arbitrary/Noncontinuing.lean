import Voronoi.Arbitrary.Allowance

/-!
# Summed multiplicity of the noncontinuing rich ties
-/

namespace Voronoi.Arbitrary

open Exponent Exponent.Nearest Set Filter Finset
open scoped Classical Topology

variable {α : Type} {L B : α → Site R3} {S T U V : Finset α}
variable {i j k l : α} {x y z p v : R3} {t r s : ℝ} {a b d m n G : ℕ}

open Draw

variable [Fintype α] {A : Finset R3}

noncomputable def mult (L : α → Site R3) (x : R3) := (winners L x).card

theorem mult_bound (L : α → Site R3) (x : R3) : mult L x ≤ Fintype.card α :=
  card_le_univ _

theorem winners_eq (h : Exact L T x) : winners L x = T := (exact_winners _ _).unique h

def Bad (L : α → Site R3) (x : R3) :=
  Rich L (winners L x) x ∧ ¬ Continues L (winners L x) x

noncomputable def shift (f : α → Color b) (i : α) : R3 :=
  if h : (f i).val < 7 then drive ⟨_,h⟩ else 0

omit [Fintype α] in
theorem shift_color {f : α → Color b} {u : Fin 7} (e : f i = paint b u) :
    shift f i = drive u := by
  simp [shift,e,paint]

def found (L : α → Site R3) (A : Finset R3) (x : R3) (f : α → Color b) :=
  Quartet L (kept Finset.univ f) (patch A x) (shift f)

theorem Bad.test (h : Bad L x) (b : ℕ) (A : Finset R3) :
    Test (winners L x) 1 (found (b:=b) L A x) := by
  apply test_four singles_sub h.1.1 h.1.2
  intro U sub n
  have e := exact_winners L x
  obtain ⟨i,hi,m,u,d,g⟩ := crossing e h.2 (sub.trans singles_sub)
    (singles_triple e.tied sub n) (patch_near A x)
  refine ⟨i,hi,m,u,d,?_⟩
  intro f p
  apply g.quartet n m ((intersect (subset_univ _)).trans p.1)
  · intro j hj
    have ne : j ≠ i := fun a => m (a ▸ hj)
    rw [shift_color (p.2 _ (mem_insert_of_mem hj)),fourth_else ne,drive_zero]
  · rw [shift_color (p.2 _ (mem_insert_self _ _)),fourth_self]

theorem bad_bin (c : Allowance (Fintype.card α) d G) (p : 0 < b) (l : b ≤ Fintype.card α)
    (h : ∀ x ∈ A, Bad L x) (s : ∀ x ∈ A, b ≤ mult L x ∧ mult L x < 2*b) :
    ∑ x ∈ A, mult L x ≤ d * (G * (Fintype.card α)^2) := by
  have trials : Trials A (winners L) 1 (found (b:=b) L A) :=
    ⟨p,le_rfl,s,fun x m => (h x m).test _ _⟩
  have pay (f : α → Color b) : (hits A (found L A) f).card ≤
      G * (kept Finset.univ f).card^2 :=
    GenericCost.quartets c.generic (L:=L) (w:=shift f) (card_le_univ _) (hits_sub A _ f)
      (fun _ m => (mem_hits.mp m).2)
  have size := trials.quartets (V:=Finset.univ) (by rwa [card_univ]) pay
  rw [card_univ] at size
  refine (twice_mass (fun x m => (s x m).2) size).trans ?_
  exact (le_of_eq (by ring : 2 * (322*factor*G*(Fintype.card α)^2) =
    (644 * factor)*G*(Fintype.card α)^2)).trans
      ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (c.sample (by decide)))).trans_eq (by ring))

theorem bad_weight (c : Allowance (Fintype.card α) d G) (h : ∀ x ∈ A, Bad L x) :
    ∑ x ∈ A, mult L x ≤ d * transferCost (Fintype.card α) G := by
  have range (x) (m : x ∈ A) : 0 < mult L x ∧ mult L x ≤ Fintype.card α :=
    ⟨lt_of_lt_of_le (by decide) (h x m).1.three,mult_bound _ _⟩
  exact (bins (le_refl (Nat.log 2 (Fintype.card α) + 1)) range (mass:=mult L) (fun _ p l _ sub =>
    bad_bin c p l (fun x m => h x (sub m)))).trans_eq (by unfold transferCost; ring)

theorem bad_list (L : α → Site R3) (c : Allowance (Fintype.card α) d G) :
    ∃ A : Finset R3, (A : Set R3) = {x | Bad L x} ∧
      ∑ x ∈ A, mult L x ≤ d * transferCost (Fintype.card α) G :=
  list_by_mass (fun _ h => lt_of_lt_of_le (by decide) (show Bad L _ from h).1.three)
    (fun _ g => bad_weight c (fun _ m => g m))

end Voronoi.Arbitrary
