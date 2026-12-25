import Voronoi.NamedKeys.Compose

/-!
# Choosing the inner tests independently
-/

namespace Voronoi.NamedKeys

open Finset Exponent Exponent.Count StarTriples Compression Towers LocalKeys
open scoped Classical
noncomputable section

variable {α β γ Z : Type} [LinearOrder α]
variable {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {M N : Finset (Finset α)} {i j : Finset α}
variable {n m b c h k L J D : ℕ} {a : Bool} {K G R t : ℝ}
variable {U Y : Type} {p q : Finset α → U} {w : Finset α → Y}
variable {T : Rows α Z n}
variable {κ : Type} {name : α → α → κ}

variable [Finite α] [NormedAddCommGroup U] [NormedSpace ℝ U] [MetricSpace Y] [Nonempty Y]
variable {r : Finset α → γ}

theorem Check.refine (s : Check name M p h L c J K) (k : 1 ≤ K) (l : 0 < b)
    (fees : ∀ i ∈ M, Realizes (Overlay.fiber M p i) r Y h L b D K) :
    Places name M r (U × Y) h L (b+c) (D+J) K := by
  have t (x : U) (m : x ∈ M.image p) :
      Realizes (M.filter fun j => p j = x) r Y h L b D K := by
    obtain ⟨i,u,rfl⟩ := mem_image.mp m
    exact fees i u
  unfold Realizes at t
  choose! v a f using t
  let z := fun i => v (p i) i
  have same (i) (j) (m : j ∈ Overlay.fiber M p i) : z j = v (p i) j := by
    unfold z
    rw [(mem_filter.mp m).2]
  have ok (i) (m : i ∈ M) : Test (Overlay.fiber M p i) z h L b D K := by
    apply Test.isometry (a (p i) (mem_image_of_mem _ m)) (zero_le_one.trans k)
    intro j n l d
    rw [same i j n,same i l d]
  obtain ⟨w,y,g⟩ := s.compose k l ok
  refine ⟨w,y,fun i m j n eq => ?_⟩
  obtain ⟨d,x⟩ := g i j eq
  have u : j ∈ Overlay.fiber M p i := mem_filter.mpr ⟨n,d.symm⟩
  exact f _ (mem_image_of_mem _ m) i (mem_filter.mpr ⟨m,rfl⟩) j u (x.trans (same i j u))

end
end Voronoi.NamedKeys
