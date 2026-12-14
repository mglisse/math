import Voronoi.Anchors.Passage

/-!
# Paying for a single logarithmic grouping
-/

namespace Voronoi.Anchors

open Finset Exponent Exponent.Count Nearest Budget Orders Short
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j : Finset S.label} {x y : S.label}
variable {k m b n h D r q l : ℕ} {K R H c δ M ε s : ℝ} {N : R3}
variable {A : Finset R3} {f : Grid A} {g : Finset S.label → R3}

def Placed (S : Sample R3 χ) := ∃ (A : Finset R3) (f : Grid A), Tiles f S.M (feet S) S.d

theorem depths (next : Feasible (χ:=χ) 0 (fun _ => Packed)) :
    Feasible (χ:=χ) 1 (fun _ => Placed) := by
  refine next.split 1 1 ?_
  rintro _ S ⟨A,f,w⟩
  have sm : S.M.card < 2^(levels S.n) := S.size.trans_lt (levels_large _)
  obtain ⟨r,h,g⟩ := w.divide sm
  refine ⟨ℕ,r,?_,?_⟩
  · have sub : S.M.image r ⊆ range (levels S.n) := by
      intro b hb
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hb
      exact mem_range.mpr (h i hi)
    rw [pow_one,one_mul]
    convert (card_le_card sub).trans_eq (card_range _) using 1
    congr 2
    exact Subsingleton.elim _ _
  intro i _
  obtain ⟨p,a⟩ := g (r i)
  apply represents
  have sub : (S.piece r i).M ⊆ S.M := fun _ h => (mem_fiber.mp h).1
  refine ⟨A,f,p,w.restrict sub,?_⟩
  change Layer f (fiber S.M r i) (feet S) S.d p
  have eq : fiber S.M r i = S.M.filter fun j => r j = r i := by
    ext j
    rw [mem_fiber,mem_filter]
  rw [eq]
  exact a

theorem position (V : Motion χ) (next : Feasible (χ:=χ) 0 (fun _ => Root)) :
    Feasible (χ:=χ) 1 (fun _ _ => True) := by
  obtain ⟨D,s⟩ := Spatial.packing R3 8
  refine (depths (on_layer V next)).fixed_partition (D*2+1) ?_
  intro _ S _
  let A := S.M.biUnion (feet S)
  have inside (i) (hi : i ∈ S.M) : feet S i ⊆ A :=
    fun _ e => mem_biUnion.mpr ⟨i,hi,e⟩
  obtain ⟨F,u⟩ := grids s A
  choose! c low pad using fun i (h : i ∈ S.M) =>
    u _ (inside _ h) _ (S.positive_d i h) (exact_width h)
  refine ⟨ℕ,c,?_,?_⟩
  · have sub : S.M.image c ⊆ range (D*2+1) := by
      intro b hb
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hb
      exact mem_range.mpr (low i hi)
    convert (card_le_card sub).trans_eq (card_range _) using 1
    congr 2
    exact Subsingleton.elim _ _
  intro i _
  apply represents
  refine ⟨A,F (c i),?_,fun _ h => inside _ (mem_fiber.mp h).1,?_⟩
  · intro j hj
    obtain ⟨x,hx,_⟩ := (S.s.mark _ (mem_fiber.mp hj).1).attained
    exact ⟨_,mem_feet (S:=S) hx⟩
  intro j hj
  obtain ⟨m,e⟩ := mem_fiber.mp hj
  rw [← e]
  exact pad j m

end
end Voronoi.Anchors
