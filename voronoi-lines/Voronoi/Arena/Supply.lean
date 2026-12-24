import Voronoi.Arena.Panel

/-!
# A single layout preserves every local test
-/

namespace Voronoi.Arena

open Finset Exponent Exponent.Nearest Departure
open scoped Classical
noncomputable section

variable {f : Frame R3} {A B t r s δ K M α θ : ℝ} {O X Y N P Q : R3}
variable {ι : Type} {L L' : ι → Site R3} {a b c d i j : ι}
variable {I V : Finset ι} {u v w : Site R3}
variable {n m k h : ℕ} {l z : Fin n → ℝ} {e : Fin m ↪o Fin n} {p q : Fin n}

open Filter Exposure
open scoped Topology
variable {S : Sample R3 (some h)} {Y₀ : Layout S} {Ω : Finset R3}
variable {a b c d : S.label} {W V : Finset S.label}

structure Supply (S : Sample R3 (some h)) (f : Frame R3) (l z : Fin n → ℝ)
    (Ω : Finset R3) (Y : Layout S) : Prop where
  panel : Panel f l S.L Y.1
  kept : ∀ O ∈ Ω, ∀ k W a b c V,
    View f (l k) (z k) O (S.X W) (S.L a) (S.L b) (S.L c) →
    View f (l k) (z k) O (Y.2 (W,a,b,V)) (Y.1 a) (Y.1 b) (Y.1 c)

theorem supply (S : Sample R3 (some h)) (f : Frame R3) (Ω : Finset R3)
    (x : Axial.Windows patternFormat l z) :
    ∃ Y, Supply S f l z Ω Y ∧ Good Y (fun _ _ _ _ _ => True) := by
  apply realize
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
end Voronoi.Arena
