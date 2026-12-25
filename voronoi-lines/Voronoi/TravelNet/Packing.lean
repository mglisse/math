import Voronoi.TravelNet.Nearby

/-!
# Only boundedly many representatives per vertex
-/

namespace Voronoi.TravelNet

open Finset Exponent Exponent.Count Grouping Synchrony
open scoped Classical
noncomputable section

variable {α : Type} [Fintype α] {F : α → α → Prop} {x : α}
variable {P : Edges F → R3} {w : Edges F → ℝ} {e f k : Edges F}
variable {B q n : ℕ} {S : Finset (Edges F)} {g : Edges F → Edges F}

theorem bound (p : Data P w) (t : Net univ S (key P w) w w g)
    (pack : Spatial.Packing (R3 × ℝ) 201000000 B) (x : α) : (around g x).card ≤ B*2 := by
  by_cases occ : ∃ e : Edges F, touches x e
  case neg =>
    have z : around g x = ∅ := by
      apply eq_empty_of_forall_notMem
      intro i v
      obtain ⟨e,h,_⟩ := mem_image.mp v
      exact occ ⟨e,(mem_filter.mp h).2⟩
    simp [z]
  obtain ⟨e,u⟩ := occ
  have pos := p.pos e
  have inj : Set.InjOn (key P w) ↑(around g x) := by
    intro i hi j hj eq
    by_contra ne
    have v := separated p t u hi hj ne
    rw [eq,dist_self] at v
    linarith only [pos,v]
  rw [← card_image_of_injOn inj]
  refine pack 2 (w e/1000000) (by positivity) (key P w e) _ ?_ ?_
  · intro y hy
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    linarith only [(nearby p t u hj).2.2]
  intro W sub card
  obtain ⟨y,hy,z,hz,ne⟩ := one_lt_card.mp (by omega : 1 < W.card)
  obtain ⟨j,hj,rfl⟩ := mem_image.mp (sub hy)
  obtain ⟨k,hk,rfl⟩ := mem_image.mp (sub hz)
  linarith only [separated p t u hj hk (fun eq => ne (congrArg (key P w) eq)),
    Spatial.dist_le hy hz,pos]

end
end Voronoi.TravelNet
