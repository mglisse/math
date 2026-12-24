import Voronoi.Lookup.Spans

/-!
# One record and one choice from a list
-/

namespace Voronoi.Lookup

open Finset Timeline Endpoint Joint Menu Tickets
open scoped Classical
noncomputable section

variable {α β γ ι κ : Type} {s t l k m n b C D L r h M : ℕ}
variable {u : ι → ℕ} {i j w : ι} {f : Family u α β}
variable {d : α → Bool} {v : α} {a : Bool} {e : β}

theorem decode [DecidableEq ι] {I : Finset ι} (first : ι → ι) (row : ι → β)
    (out : ι → Finset β) (size : ∀ j, (out j).card ≤ L)
    (stored : (I.image first).card ≤ M)
    (available : ∀ i ∈ I, row i ∈ out (first i))
    (inj : ∀ i ∈ I, ∀ j ∈ I, first i = first j → row i = row j → i = j) :
    I.card ≤ M * L := by
  let B (j : ι) := (out j).image (Prod.mk j)
  refine le_trans (card_le_card_of_injOn (t:=(I.image first).biUnion B)
    (fun i => (first i,row i)) ?_ ?_) ?_
  · exact fun i mi => mem_biUnion.mpr ⟨_,mem_image_of_mem _ mi,mem_image_of_mem _ (available i mi)⟩
  · exact fun i hi j hj e => inj i hi j hj (congrArg Prod.fst e) (congrArg Prod.snd e)
  · refine card_biUnion_le.trans ?_
    have a (j) (_ : j ∈ I.image first) : (B j).card ≤ L := card_image_le.trans (size _)
    exact (sum_le_sum a).trans ((sum_const_nat (fun _ _ => rfl)).le.trans
      (Nat.mul_le_mul_right _ stored))

variable {ρ : γ → Type} {F : ∀ a, Family u α (ρ a)} {p r₀ r₁ : γ}

variable [Fintype γ] [Fintype ι] [LinearOrder ι] [∀ a, Fintype (ρ a)]
variable (z : ∀ a, View (F a) L)

omit [Fintype γ] in
theorem found_size (g : Triangle F p) (rows : ∀ s, Fintype.card (ρ s) ≤ M)
    (r s : γ) (c : Bool) : (found z r s c).card ≤ L * M * L := by
  refine decode (z s).start (F r).row (readAt z r s c) (fun _ => (z r).size _ _)
    ((card_le_card (image_mono _ (subset_univ _))).trans ((z s).paid.trans
      (Nat.mul_le_mul_left _ (rows s)))) (fun _ h => (mem_filter.mp h).2.2) ?_
  intro i hi j _ e q
  exact g.two (mem_filter.mp hi).2.1 q (((z s).used i).symm.trans
    ((congrArg (F s).row e).trans ((z s).used j)))

def reads (a L : ℕ) := L + (a*a*2)*(L*L)

include z in
theorem covered (g : Triangle F p) (rows : ∀ s, Fintype.card (ρ s) ≤ M) :
    Fintype.card ι ≤ reads (Fintype.card γ) L * M := by
  let S : Finset (γ × γ × Bool) := univ
  let B (y : γ × γ × Bool) := found z y.1 y.2.1 y.2.2
  have sub : (univ : Finset ι) ⊆ (univ.image (z p).start) ∪ S.biUnion B := by
    intro i _
    rcases recover z g i with h|⟨r,s,c,h⟩
    · exact mem_union_left _ h
    · exact mem_union_right _ (mem_biUnion.mpr ⟨(r,s,c),mem_univ _,h⟩)
  have size (y) (_ : y ∈ S) : (B y).card ≤ L*M*L := found_size z g rows _ _ _
  rw [← card_univ]
  refine (card_le_card sub).trans ((card_union_le _ _).trans ?_)
  refine (Nat.add_le_add ((z p).paid.trans (Nat.mul_le_mul_left _ (rows p)))
    (card_biUnion_le.trans (sum_le_sum size))).trans_eq ?_
  rw [sum_const_nat (fun _ _ => rfl),show S = univ from rfl,card_univ,
    Fintype.card_prod,Fintype.card_prod,Fintype.card_bool,reads]
  ring

end
end Voronoi.Lookup
