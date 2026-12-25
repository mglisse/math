import Voronoi.LocalMount.Sheets

/-!
# Choosing the core and all later observations
-/

namespace Voronoi.LocalMount

open Finset Exponent Exponent.Count Exponent.Nearest Endpoint ContactOrder StarTriples Compression Mount LocalKeys
open scoped Classical
noncomputable section

variable {d n m b h L J k D : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F : Finset Z} {V : Bool → Z → β} {e z : Z}
variable {a o : Bool} {K G : ℝ} {i j : Fin n} {t : Fin b ↪o Fin n}
variable {U : Type} [MetricSpace U] {p : Base S U}
variable {A : Sheet S Z n}

variable {R : Z → Annuli n (16*K)}

structure Selected (p : Base S U) (A : Sheet S Z n) (R : Z → Annuli n (16*K)) : Prop where
  core : ∀ e, A.C e ∈ pairs S (A.l e)
  step : ∀ e i, A.X i e ∈ pairs S (A.l e)
  near : ∀ e a, lengthAt p.place (A.f e) (A.C e) a ≤ (R e).core
  inside : ∀ e i a, lengthAt p.place (A.f e) (A.X i e) a ∈
    Set.Icc ((R e).lo i) ((R e).hi i)

theorem choices {f : Z → Edge S}
    (w : ∀ e : Z, Witnessed p.place (pairs S) (R e) (f e)) :
    ∃ C X, Selected p ⟨f,C,X⟩ R := by
  choose v h l using fun e => (w e).1
  choose x u m using fun i e => (w e).2 i
  exact ⟨v,x,h,fun e i => u i e,l,fun e i => m i e⟩

def Sheet.origin (A : Sheet S Z n) (p : Base S U) (e : Z) (a : Bool) :=
  A.place p e a (ref (side a (A.f e)))

theorem length (p : Base S U) (A : Sheet S Z n) (e) (a) (u : Time S) :
    lengthAt p.place (A.f e) u a = dist (A.place p e a u) (A.origin p e a) := by
  cases a <;> rfl

theorem Selected.close (w : Selected p A R) (e a) :
    dist (A.place p e a (A.C e)) (A.origin p e a) ≤ (R e).core := by
  rw [←length]
  exact w.near _ _

end
end Voronoi.LocalMount
