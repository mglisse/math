import Voronoi.Mount.View
import Voronoi.ContactOrder.Weights

/-!
# At large distances use the common spatial coordinates directly
-/

namespace Voronoi.Mount

open Finset Exponent Exponent.Count Nearest Budget Endpoint Timeline ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j : Finset S.label} {x y : S.label}
variable {b n k q L C h m D : ℕ} {R K ε s t d r δ η J : ℝ}
variable {H F : Finset (Edge S)} {e w z : Edge S} {a : Bool} {P : ListData S b K} {k' : Fin b}
variable {E : Type} [MetricSpace E] {u v : Time S}

namespace Base
variable (p : Base S E)

theorem outer {A : Annuli m (16*K)} (o : 1 ≤ K) (pack : Spatial.Packing E (2+1) n)
    (z : ∀ e ∈ H, Witnessed p.place (pairs S) A e) (c : Copies H L)
    (big : ∀ k, p.R ≤ A.lo k) (test : Overlay.Test S.M p.key m K C) :
    Cheap H (L*C*(2*(n*2))) := by
  choose! t b r using fun e h => (z e h).1
  refine boxes A.core_pos pack (p.incident r) ?_
  rintro F sub ⟨e,h⟩ close
  apply projected (fewer c sub)
  suffices d : Cheap (F.image labels) C by
    convert d using 1
    congr 1
    exact Subsingleton.elim _ _
  refine test (mark S (t e)) (real_pair (b _ (sub h))) (enlarge o A) _ ?_
  intro a m
  obtain ⟨f,l,rfl⟩ := mem_image.mp m
  exact p.view o (b f (sub l)) (r f (sub l)) (close _ l _ h) big (z f (sub l))

end Base

end
end Voronoi.Mount
