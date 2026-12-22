import Voronoi.Scales.Code

/-!
# The contact metric has uniform packing constants
-/

namespace Voronoi.Scales

open Finset Exponent Exponent.Count Exponent.Spatial Anchors
open scoped Classical
noncomputable section

variable {α ι : Type} {a : ℝ → ℝ} {K L B C D E R r s t u v b c d h k w δ ε η θ τ : ℝ}
variable {X Y Z U V N Q O : R3} {A : Finset R3} {g : Grid A} {l m n i j : ℕ}
variable {f : Frame K A}

namespace Point
variable {x y z : Point f}

/-- The number depends only on the growth bound of the transverse unit
and the requested ratio of radii. -/
theorem packing (K : ℝ) (pb : 0 < B) :
    ∃ n, ∀ {A : Finset R3} (f : Frame K A), Packing (Point f) B n := by
  obtain ⟨L,l,a⟩ := factor K (8*(B+1))
  have p := zero_lt_one.trans_le l
  let δ := (10000000000*(L*L))⁻¹
  have h : 0 < δ := by unfold δ; positivity
  have k : 10000000000*δ*(L*L) ≤ 1 := by
    rw [mul_comm _ δ,mul_assoc]
    exact (inv_mul_cancel₀ (by positivity : 10000000000*(L*L) ≠ 0)).le
  have t : δ ≤ 1 := by
    have q : 1 ≤ L*L := one_le_mul_of_one_le_of_one_le l l
    exact inv_le_one_of_one_le₀ (by linarith only [q] : 1 ≤ 10000000000*(L*L))
  obtain ⟨n,c,w⟩ := mesh Space (max (32768*(1+L)) B) h
  refine ⟨n,?_⟩
  intro A f m r pr o S near thin
  let s := (B+1)*r
  have g : B*r < s := by unfold s; linarith
  have ps := (mul_pos pb pr).trans g
  have j := a f.law.toLaw (by positivity : 0 < r/8) ps (by unfold s; linarith)
  let tag (x : Point f) := c (code o s r x)
  let part (i : Fin n) := S.filter fun x => tag x = i
  have sub : S ⊆ univ.biUnion part :=
    fun x z => mem_biUnion.mpr ⟨tag x,mem_univ _,mem_filter.mpr ⟨z,rfl⟩⟩
  refine (card_le_card sub).trans ((Storage.union_card_le (B:=m) _ _ ?_).trans_eq ?_)
  · intro i _
    refine (thin.thin (filter_subset _ _ : part i ⊆ S) ?_).le
    have b : width (part i) ≤ r/8 := by
      refine width_le (by positivity) ?_
      intro x u y v
      obtain ⟨hx,ex⟩ := mem_filter.mp u
      obtain ⟨hy,ey⟩ := mem_filter.mp v
      exact small pr ps l j h t k (observe ps (near _ hx) g).1
        (w _ _ (size pr ps g j (near _ hx)) (size pr ps g j (near _ hy))
          (ex.trans ey.symm)).le
    linarith only [b,pr]
  simp

end Point

end
end Voronoi.Scales
