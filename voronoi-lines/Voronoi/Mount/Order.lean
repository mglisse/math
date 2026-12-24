import Voronoi.Mount.Transfer

/-!
# Transferring short witness lengths to the single-band test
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

theorem shorten {A : Annuli m J} (t : Witnessed p.place (pairs S) A e)
    (f : Fin b ↪o Fin m) (gap : K ≤ J) :
    Witnessed p.place (pairs S) (Overlay.weaken (A.select f) gap) e :=
  ⟨t.1,fun k => t.2 (f k)⟩

theorem short_length {i : Time S} (le : lengthAt p.place e i a ≤ R) (low : 2*R < p.R) :
    lengthAt p.place e i a = lengthAt (p.plan.place p.R) e i a := by
  have t : 0 ≤ R := dist_nonneg.trans le
  exact p.short (le.trans_lt (by linarith only [t,low]))

theorem local_test {A : Annuli b K} (t : Witnessed p.place (pairs S) A e)
    (low : 2*A.core < p.R) (hi : ∀ i, 2*A.hi i < p.R) :
    Witnessed (p.plan.place p.R) (pairs S) A e := by
  obtain ⟨⟨j,l,h⟩,s⟩ := t
  refine ⟨⟨j,l,fun a => (p.short_length (h a) low).ge.trans (h a)⟩,?_⟩
  intro k
  obtain ⟨x,y,d⟩ := s k
  exact ⟨x,y,fun a => by rw [←p.short_length (d a).2 (hi k)]; exact d a⟩

end Base

end
end Voronoi.Mount
