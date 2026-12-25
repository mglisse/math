import Voronoi.SmallTurns.Data

/-!
# The first mark supplies the shift and the last mark supplies the pole
-/

namespace Voronoi.SmallTurns

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies PlaneCopies Compression ContactOrder RaySteps PinnedRows
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c M H R : ℝ} {i j l l' : Fin n} {t : Fin b ↪o Fin n}
variable {T : Table S Z n} {Y : Z → R3} {U N O P Q : R3} {σ : Bool → Bool}
variable {B η ε C μ δ ξ : ℝ} {I I' : Finset S.label} {r r' : S.label}

theorem pivot (p : Fan T V E L Y K G) (h : Sizes K G μ A c)
    {f : Fin b → Fin n} (down : StrictAnti f) (lo : ∀ i, l' < f i) (hi : ∀ i, f i < j)
    (last : j < l) (q : ∀ e ∈ E, ∀ i, Small T Y e (f i) μ) :
    AngularRows.Pivot (traced T l f) V E L A c := by
  refine ⟨seen p l f,fun _ m i => move p h m ((hi i).trans last),?_,?_,?_,?_⟩
  · intro a e m z u eq i
    exact p.close_turn m u eq (hi i) last h.cap
  · intro a e m z u eq i k lt
    exact p.later_turn u m eq.symm (down lt) ((hi i).trans last) h.positive h.far
  · intro e m i
    have r := p.pin e m l (f i)
    exact p.resolves m ((hi i).trans last) (q _ m i) h.close h.tiny
      (O:=contact T l e false) (by linarith only [r,p.diam m (f i)])
  intro e m
  refine ⟨T.X l' e,p.outer _ m l',p.short m l',?_⟩
  intro a z u eq i
  exact p.resolves u ((hi i).trans last) (q _ u i) h.close h.tiny (p.initial m u eq (lo i))

end
end Voronoi.SmallTurns
