import Voronoi.SixEdges.Uniform
import Voronoi.Exposure.Slopes

/-!
# The block order survives the loss of rows for ties
-/

namespace Voronoi.SixEdges

open Finset Exponent Exponent.Count Exponent.Nearest
open scoped Classical
noncomputable section


open Local Log Exposure
variable {d n m q D : ℕ} {S : Sample R3 (some d)} {G : TestGraph S q}
variable {Y : Layout S} {safe : Safety S}
variable {s : Scale R3} {O T P U Q R : R3} {f : Frame R3} {δ ε κ K : ℝ} {A : Annuli n κ}

theorem exposed (w : Trail G s O f.T δ A) (p : 0 < δ) (le : 2*δ ≤ ε)
    (g : Good Y safe) (r : Room Y s O δ A) (pk : 0 < K)
    (test : Test R3 q D (K+1) ε)
    (a : Side S s O G.i Q P f.N K δ) (b : Side S s O G.j R U f.N K δ)
    (size : 1/K ≤ ‖Q-R‖) (perp : Q-R = ‖Q-R‖ • f.N) (many : charge q D d < n) :
    Blocks G := by
  obtain ⟨_,_,_,fine,run⟩ := w.take p le test.small g r
    (m:=defects q D+1) (V:=univ) (by
      rw [card_univ,Fintype.card_fin]
      unfold charge at many
      omega)
  exact test.block run fine (a.move g r pk le) (b.move g r pk le)
    ((one_div_le_one_div_of_le pk (by linarith)).trans size) perp (Nat.lt_succ_self _)

end
end Voronoi.SixEdges
