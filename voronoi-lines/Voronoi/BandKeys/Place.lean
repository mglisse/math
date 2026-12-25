import Voronoi.BandKeys.Rows

/-!
# Putting a band order and an arbitrary spatial test in the same dimension
-/

namespace Voronoi.BandKeys

open Finset Exponent Exponent.Count StarTriples Compression LocalKeys
open scoped Classical
noncomputable section

variable {α β Z : Type} [LinearOrder α]
variable {E : Finset Z} {V : Bool → Z → β} {e z : Z}
variable {M : Finset (Finset α)} {s t : ℤ} {r : Finset α → ℤ}
variable {n h L J : ℕ} {a : Bool} {K : ℝ} {T : Rows α Z n}

theorem line (p : Realizes M r ℝ h L n J K) (g : 0 ≤ K) :
    Realizes M r R3 h L n J K := by
  obtain ⟨f,t,z⟩ := p
  let U : R3 := EuclideanSpace.single (0 : Fin 3) (1:ℝ)
  have u : ‖U‖ = 1 := by unfold U; rw [EuclideanSpace.norm_single,norm_one]
  let w (i) := f i • U
  have v (i j) : dist (f i) (f j) = dist (w i) (w j) := by
    unfold w
    rw [dist_eq_norm,dist_eq_norm,← sub_smul,norm_smul,u,mul_one]
  refine ⟨w,t.isometry g (fun i _ j _ => v i j),?_⟩
  intro i m j l eq
  apply z _ m _ l
  exact dist_eq_zero.mp ((v i j).trans (dist_eq_zero.mpr eq))

theorem place (p : Test M r h L n J) (g : 8 ≤ K) :
    Realizes M r R3 h L n J K :=
  line (realizes p g) (by linarith only [g])

theorem extend {Y : Type} [MetricSpace Y] {γ : Type} {z : Finset α → γ}
    {m B : ℕ} (p : Realizes M z Y h L n J K) (l : n ≤ m) (b : J ≤ B) :
    Realizes M z Y h L m B K := by
  obtain ⟨f,u,v⟩ := p
  exact ⟨f,LocalKeys.Test.raise (LocalKeys.Test.longer u l) b,v⟩

end
end Voronoi.BandKeys
