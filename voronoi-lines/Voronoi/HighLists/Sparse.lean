import Voronoi.HighLists.Agree
import Voronoi.OpposedRows.Projection

/-!
# A separate high band for each connected group of at most six edges
-/

namespace Voronoi.HighLists

open Finset Exponent Exponent.Count Exponent.Nearest HighBlocks
open scoped Classical
noncomputable section

variable {d n m b h L J k : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {K B γ ξ : ℝ} {i j : Fin n} {r s : Fin (S.k+2)} {N O P Q : R3}
variable {G : TestGraph S 0} {I : Finset S.label} {l l' : S.label}

open CoreTable GraphCopies LocalLists PlaneCopies Compression
variable {T : Table S Z n}

theorem sparse (test : Test d K γ ξ B b) (big : 1 ≤ K) (p : Seen T V E L)
    (w : ∀ F ⊆ E, Small V F → Agree T F K γ ξ B b) :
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
  have c := ends test big (p.sub a) (w F a h) h ne (fun _ m => colors _ (hf m))
  exact SmallStars.projected (p.copies.sub a) (fun u _ l _ m => sm u _ (t l) _ (t m))
    c (fun _ m => mem_image_of_mem T.l m)

end
end Voronoi.HighLists
