import Voronoi.PathScales.Entries

/-!
# Counting by the number of distinct pairs in the sample
-/

namespace Voronoi.PathScales

open Finset Exponent Exponent.Count Nearest Budget Orders Short Tier
open scoped Classical
noncomputable section

variable {d n m b h L J k q j : ℕ} {S : Sample R3 (some d)}
variable {C K G H R : ℝ} {a f g : ℕ → ℕ}
variable {γ : Type} {name : S.label → S.label → γ} {π₀ : γ → S.label}
variable {P₀ : S.label → S.label → Prop} {marks : Finset S.label → Finset γ}
variable {S₀ : Finset R3} {p : SpatialTree.Levels S₀} {u v : ↥S.M → SpatialTree.Node p}

open Transverse TwoScales

theorem count [LinearOrder γ] [Fintype γ] (a : Copies.Names S.M π₀ name marks)
    (card : Fintype.card γ ≤ S.n^2) (pc : 0 ≤ C) (pr : 2 ≤ R)
    (pack : Spatial.Packing (R3 × ℝ) (64*(8*1+2)^4) n)
    (pk : Spatial.Packing (R3 × ℝ) (64*(8*(1*(16*R))+2)^4) m)
    (tree : Spatial.Packing (R3 × ℝ) 32 k)
    (loc : Placed S C P₀) (inside : Hulls.Projects S (tagAt S) j)
    (test : NodeRows.Test S name (PathLengths.length S P₀) C R (PathGrid.rank (levels S.n))
      (n*2) b J) :
    S.M.card ≤ (support S.M).card * PathGrid.toll n m k (b+1) J (113*j) (levels S.n) := by
  obtain ⟨S₀,p,u,v,low,r,t,w⟩ := loc
  have sm : Fintype.card ↥S.M ≤ 2^(levels S.n) := by
    rw [Fintype.card_coe]
    exact S.size.trans (levels_large _).le
  have eq : (univ : Finset ↥S.M).image (fun i => marks i.val) = S.M.image marks := by
    ext x
    constructor
    · intro w
      obtain ⟨j,_,rfl⟩ := mem_image.mp w
      exact mem_image_of_mem marks j.property
    intro w
    obtain ⟨j,l,rfl⟩ := mem_image.mp w
    exact mem_image.mpr ⟨⟨j,l⟩,mem_univ _,rfl⟩
  have d₀ := names card
  have p₀ : levels S.n ≤ PathGrid.rank (levels S.n) := by unfold PathGrid.rank; omega
  have h := PathGrid.count low (covers a t w)
    (fun i => (a.size _ i.property).trans (S.s.size _ i.property)) (by omega)
    (by have := S.small; omega) d₀ sm (by linarith only [pr] : 1 ≤ 16*R)
    pack pk tree (Nat.succ_pos b)
    (NodeRows.geometric pc pr test (d₀.trans (Nat.pow_le_pow_right (by decide) p₀)))
    (projected a inside) (overlap a (radius_local r))
  rw [eq,card_image_of_injOn a.inj] at h
  exact h.trans (Nat.mul_le_mul_right _ a.supported)

end
end Voronoi.PathScales
