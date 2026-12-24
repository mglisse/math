import Voronoi.Arena.Traces

/-!
# Discarding the few failed observations of a fixed four-line test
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

theorem Supply.sub (v : Supply S f l z Ω Y₀) (e : Fin m ↪o Fin n) :
    Supply S f (l ∘ e) (z ∘ e) Ω Y₀ :=
  ⟨⟨fun _ => v.panel.keeps _,fun _ => v.panel.order _⟩,fun _ m _ => v.kept _ m _⟩

def Active (S : Sample R3 (some h)) (V : Finset S.label) (f : Frame R3)
    (A B : ℝ) (O : R3) := Clear S V (fun W => Ray f A B O (S.X W))

theorem active (f : Frame R3)
    (u : Axial.Windows patternFormat l z) (O : R3) (y : V.card ≤ 4) :
    Reach.Usually (Exposure.loss h 4) (fun k => Active S V f (l k) (z k) O) :=
  Exposure.clear (band:=fun k W => Ray f (l k) (z k) O (S.X W))
    (fun _ _ _ a b => a.unique b u) y

theorem Supply.hit (v : Supply S f l z Ω Y₀)
    (y : Good Y₀ (fun _ _ _ _ _ => True)) (o : O ∈ Ω)
    (r : Active S V f (l p) (z p) O)
    (ma : a ∈ V) (mb : b ∈ V) (mc : c ∈ V) (md : d ∈ V)
    (ac : a ≠ c) (bc : b ≠ c) (ad : a ≠ d) (bd : b ≠ d)
    (color : ∀ i ∈ V, S.color i = S.color a ∨ S.color i = S.color b)
    (w : Seen S f (l p) (z p) O a b c) :
    Target f (l p) (z p) O (Y₀.1 a) (Y₀.1 b) (Y₀.1 c) (Y₀.1 d) := by
  obtain ⟨W,t,k⟩ := w
  have g := y.pair (r W k.ray a b t ma mb color)
  exact (v.kept _ o _ _ _ _ _ V k).target g.tie (g.strict c mc ac.symm bc.symm)
    (g.strict d md ad.symm bd.symm)

end
end Voronoi.Arena
