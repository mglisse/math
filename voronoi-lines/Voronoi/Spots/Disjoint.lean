import Voronoi.Spots.Test

/-!
# Size of a disjoint system of requests
-/

namespace Voronoi.Spots

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Anchors
open scoped Classical
noncomputable section

variable {α : Type} [Fintype α] [LinearOrder α]
variable {L : α → Site R3} {M U V : Finset (Finset α)} {X : Finset α → R3}
variable {i j : Finset α} {ε : ℝ} {a b k n r : ℕ} {e : α × α}


theorem disjoint {u : ℕ → ℕ} (p : 1 ≤ Fintype.card α) (sk : Skew L)
    (test : Test ε u) (w : ∀ i ∈ M, i.card = 3 ∧ Exact L i (X i))
    {f : Finset α → α × α} (g : ∀ i ∈ M, f i ∈ two i)
    (h : ∀ i ∈ M, ∀ j ∈ M, f i = f j → ∀ z ∈ halo L X ε i, z ∈ halo L X ε j → i = j) :
    M.card ≤ 256 * ((support M).card * u (levels (Fintype.card α))) := by
  have y : Family L M 1 := fun i m => ⟨(w i m).1,X i,(w i m).2⟩
  obtain ⟨U,sub,price,⟨c⟩⟩ := y.retain sk (by decide)
  obtain ⟨H,d,q⟩ := prescribe (X:=X) (f:=f) p sk test c
    (fun i m => (w _ (sub m)).2) (fun _ m => g _ (sub m))
  letI : Nonempty α := Fintype.card_pos_iff.mp p
  choose! t l eq good using q
  refine price.trans (Nat.mul_le_mul_left _ (le_trans ?_
    (d.trans (Nat.mul_le_mul_right _ (card_le_card (support_mono sub))))))
  apply card_le_card_of_injOn t (fun _ m => l _ m)
  intro i mi j mj e
  have eq₀ : t i = t j := e
  exact h i (sub mi) j (sub mj) ((eq _ mi).symm.trans (eq₀.symm ▸ eq _ mj))
    _ (good _ mi) (eq₀.symm ▸ good _ mj)

omit [Fintype α] [LinearOrder α] in
theorem halo_size (p : 0 ≤ ε) (L : α → Site R3) (X : Finset α → R3)
    (u : i.card = 3) : (halo L X ε i).Nonempty := by
  obtain ⟨x,m⟩ := card_pos.mp (by omega : 0 < i.card)
  have s : (L x).foot (X i) ∈ cloud L X i := mem_image_of_mem _ m
  have a := Spatial.dist_le s s
  rw [dist_self] at a
  exact ⟨_,_,s,by rw [dist_self]; exact mul_nonneg p a⟩

omit [Fintype α] [LinearOrder α] in
theorem reach (p : 0 < ε) (w : Spatial.width (cloud L X j) ≤ Spatial.width (cloud L X i))
    {z : R3} (v : z ∈ halo L X (ε/2) j) (u : z ∈ halo L X (ε/2) i) :
    ∃ x ∈ cloud L X j, x ∈ halo L X ε i := by
  obtain ⟨x,m,s⟩ := v
  obtain ⟨y,n,t⟩ := u
  refine ⟨x,m,y,n,(dist_triangle_left x y z).trans ?_⟩
  linarith only [s,t,mul_le_mul_of_nonneg_left w p.le]

end
end Voronoi.Spots
