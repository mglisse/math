import Voronoi.Exponent.Storage

/-!
# Recovering a clique by reading records at a shared endpoint
-/

namespace Voronoi.Endpoint

open Finset
open scoped Classical
noncomputable section

variable {α ι : Type} {k : ℕ}

open Exponent.Storage

abbrev Record (ι α : Type) := ι × α × α

def ends (e : Record ι α) : Finset α := {e.2.1, e.2.2}

def Reads (U : Finset (Record ι α)) (S : Finset α)
    (level : Record ι α → ℕ) (read : Record ι α → Finset (Record ι α)) : Prop :=
  (∀ e ∈ U, e.2.1 ∈ S ∧ e.2.2 ∈ S ∧ e.2.1 ≠ e.2.2) ∧
  ∀ e ∈ U, ∀ f ∈ U, level f ≤ level e → e.2.1 ∈ ends f → e ∈ read f

variable {U : Finset (Record ι α)} {S : Finset α}
variable {level : Record ι α → ℕ} {read : Record ι α → Finset (Record ι α)}

theorem reconstruct [DecidableEq ι] (size : S.card = k+2) (use : Reads U S level read)
    (cover : Covers U S) :
    ∃ e ∈ U, ∃ E ∈ generate read {e} k, E ⊆ U ∧ E.biUnion ends = S := by
  induction k generalizing U S with
  | zero =>
    obtain ⟨e,he⟩ := contains_edge cover (by omega)
    obtain ⟨x,y,d⟩ := use.1 _ he
    have sub : ends e ⊆ S := by simpa [ends,insert_subset_iff] using And.intro x y
    have h := eq_of_subset_of_card_le sub (by simp [ends,size,d])
    exact ⟨e,he,{e},by simp [generate],singleton_subset_iff.mpr he,by simp [h]⟩
  | succ k ih =>
    obtain ⟨e,he,top⟩ := exists_max_image U level (contains_edge cover (by omega))
    obtain ⟨x,y,d⟩ := use.1 _ he
    let T := S.erase e.2.2
    let V := U.filter fun f => f.2.1 ∈ T ∧ f.2.2 ∈ T
    have sub : V ⊆ U := filter_subset _ _
    have card : T.card = k+2 := by rw [show T = _ from rfl,card_erase_of_mem y]; omega
    have r : Reads V T level read := by
      refine ⟨fun f hf => ⟨(mem_filter.mp hf).2.1,(mem_filter.mp hf).2.2,
        (use.1 _ (sub hf)).2.2⟩,fun f a g b => use.2 _ (sub a) _ (sub b)⟩
    have c : Covers V T := by
      intro i hi j hj ne
      obtain ⟨a,ma,v⟩ := cover i (mem_of_mem_erase hi) j (mem_of_mem_erase hj) ne
      refine ⟨a,mem_filter.mpr ⟨ma,?_⟩,v⟩
      rcases v with ⟨p,q⟩|⟨p,q⟩ <;> rw [p,q] <;> exact ⟨by assumption,by assumption⟩
    obtain ⟨i,mi,F,mF,g,h⟩ := ih card r c
    have b : e.2.1 ∈ F.biUnion ends := h.symm ▸ (show e.2.1 ∈ T from mem_erase.mpr ⟨d,x⟩)
    obtain ⟨z,mz,w⟩ := mem_biUnion.mp b
    have t := sub (g mz)
    have get : e ∈ F.biUnion read := mem_biUnion.mpr ⟨z,mz,use.2 _ he _ t (top _ t) w⟩
    refine ⟨i,sub mi,insert e F,mem_biUnion.mpr ⟨F,mF,mem_image_of_mem _ get⟩,
      insert_subset he (g.trans sub),?_⟩
    rw [biUnion_insert,h]
    ext a
    by_cases v : a = e.2.2
    · simp [ends,v,y]
    · by_cases l : a = e.2.1
      · simp [ends,l,x]
      · simp [ends,T,v,l]

end
end Voronoi.Endpoint
