import Voronoi.MixedLists.Edges
import Voronoi.OpposedRows.Projection

/-!
# A separate parabolic comparison for each six-edge test
-/

namespace Voronoi.MixedLists

open Finset Exponent Exponent.Count Exponent.Nearest MixedBlocks
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K D A c M H R C B η δ ξ : ℝ} {i j : Fin n} {t : Fin b ↪o Fin n}
variable {U N O P Q : R3} {σ : Bool → Bool}
variable {I I' : Finset S.label} {l l' : S.label}
variable {G : TestGraph S 0} {r s : Fin (S.k+2)}

open CoreTable GraphCopies LocalLists PlaneCopies Compression
variable {T : Table S Z n}

theorem sparse (test : Test d C c η δ ξ B b) (u : Lines T E ξ) (p : Seen T V E L)
    (w : ∀ F ⊆ E, Small V F → Agree T F C c η δ ξ B b) :
    ThinAt V E ((L+1)^2 * (16*2)) := by
  refine GraphCopies.classes p.copies ?_
  intro W sub sm
  refine (p.sub sub).roles ?_
  intro H hh r s ne colors
  apply SmallStars.continuing
  apply SmallStars.few
  intro F hf h
  have t := hf.trans hh
  have a := t.trans sub
  have c := ends test (p.sub a) (u.sub a) (w F a h) h ne (fun _ m => colors _ (hf m))
  exact SmallStars.projected (p.copies.sub a) (fun u _ l _ m => sm u _ (t l) _ (t m))
    c (fun _ m => mem_image_of_mem T.l m)

end
end Voronoi.MixedLists
