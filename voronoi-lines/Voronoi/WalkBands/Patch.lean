import Voronoi.WalkBands.Centers

/-!
# Applying the patch estimates in one connected set
-/

namespace Voronoi.WalkBands

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies LocalLists Endpoint ContactOrder ListCopies SmallStars
open scoped Classical
noncomputable section

variable {d n m b h L J k : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E H : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G c η : ℝ} {i j : Fin n} {r s : Fin (S.k+2)}
variable {T : Table S Z n}
variable {F W : Finset Z} {t : Fin b ↪o Fin n} {δ τ σ R : ℝ} {a₁ a₂ : Bool}
variable {P : ListData S n K} {f : Z → Edge S}
variable {B : Scale R3} {j₀ : ℕ} {u₀ : ℝ} {M : Finset (Edge S)}

structure Setup (K η δ : ℝ) : Prop where
  good : 0 < η
  small : 4*η ≤ 1
  cap : 1000*δ ≤ 1
  room : 2000*(4*η) ≤ δ
  width : 8 ≤ (1000*δ)^2*((K/4)/3000)

theorem patch (w : Model T V F P f) (p : Narrow P (F.image f) 6 η B) (m : Small V F)
    (t : Tight T F (δ*B.D)) (z : Setup K η δ) :
    Patch (inflate P) (F.image f) 6 (4*η) B δ := by
  refine ⟨inflated p z.small,z.cap,z.room,z.width,?_,centers w p m⟩
  intro a X h' Y g'
  obtain ⟨x,h,rfl⟩ := mem_image.mp h'
  obtain ⟨y,g,rfl⟩ := mem_image.mp g'
  change ‖P.Q (f y) a-P.Q (f x) a‖ ≤ δ*B.D
  rw [w.Q g,w.Q h]
  exact (components (t _ g _ h) a).1

theorem ends (w : Model T V F P f) (p : Far P (F.image f) 6 η) (m : Small V F)
    (test : SixEdges.Test R3 0 j₀ (10000+1) (2000*δ)) (many : Exposure.charge 0 j₀ d < n)
    (z : Setup K η δ) (v : Vertical T F B) (t : Tight T F (δ*B.D))
    (l : Along T F B δ) (c : Colors T F r s) : SixEdges.Ends (projectedPairs (F.image f)) := by
  obtain ⟨e,h⟩ := m.used
  refine SixEdges.ends (patch w (narrow w p v) m t z) (mem_image_of_mem f h)
    (card_image_le.trans m.size) (w.roles c) ?_ test many
  intro X i' k j
  obtain ⟨x,i,rfl⟩ := mem_image.mp i'
  change ‖Patch.dir P B (f x) k-Patch.dir P B (f e) j‖ ≤ δ
  rw [w.dir_eq i,w.dir_eq h]
  exact l _ i _ h k j

end
end Voronoi.WalkBands
