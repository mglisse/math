import Voronoi.LocalAdvice.Stable

/-!
# Charts impose finitely many open conditions on one layout
-/

namespace Voronoi.LocalAdvice

open Finset Exponent Exponent.Nearest Departure Arena Reach
open scoped Classical
noncomputable section

variable {f : Frame R3} {A B t r s δ K M α θ : ℝ} {O X N P Q : R3}
variable {ι : Type} {L L' : ι → Site R3} {a b c i j : ι} {u v w : Site R3}
variable {n m k h : ℕ} {l z : Fin n → ℝ} {e : Fin m ↪o Fin n} {p q : Fin n}

open Filter Exposure
open scoped Topology

theorem preserved (S : Sample R3 (some h)) (f : Frame R3) (Ω : Finset R3)
    (x : Axial.Windows patternFormat l z) :
    ∀ᶠ Y : Layout S in 𝓝 (start S), Supply S f l z Ω Y := by
  have t := (continuous_fst.tendsto (start S)).eventually (panel f S.L x)
  suffices v : ∀ᶠ Y : Layout S in 𝓝 (start S), ∀ O ∈ Ω, ∀ k W a b c V,
      View f (l k) (z k) O (S.X W) (S.L a) (S.L b) (S.L c) →
      View f (l k) (z k) O (Y.2 (W,a,b,V)) (Y.1 a) (Y.1 b) (Y.1 c) by
    filter_upwards [t,v] with Y q r
    exact ⟨q,r⟩
  apply Ω.eventually_all.mpr
  intro O _
  simp only [eventually_all]
  intro k W a b c V u
  exact View.nearby (x:=start S) (L:=Prod.fst) (a:=a) (b:=b) (c:=c)
      (y:=fun Y => Y.2 (W,a,b,V)) u ((continuous_apply _).comp continuous_snd) continuous_fst

end
end Voronoi.LocalAdvice
