import Voronoi.LocalTilt.Colors

/-!
# A fixed finite set of directions independent of the sample
-/

namespace Voronoi.LocalTilt

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable StarTriples Compression ShiftAngles NearAxes
open scoped Classical
noncomputable section

variable {d n m b h L J : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E H : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G c η : ℝ} {i j : Fin n} {r s : Fin (S.k+2)}
variable {T : Table S Z n}
variable {p : Polar.Parameters R3 h} {t : Fin m ↪o Fin n}
variable {M D k : ℕ} {Y : Exposure.Layout S} {B : R3}

structure Net (k : ℕ) (c : ℝ) where
  code : R3 → Fin k
  axis : Fin k → R3
  near : ∀ X, ‖X‖ = 1 → ‖axis (code X)-X‖ ≤ c
  close : ∀ X Y, ‖X‖ = 1 → ‖Y‖ = 1 → code X = code Y → ‖X-Y‖ ≤ c

theorem net (pc : 0 < c) : ∃ k, Nonempty (Net k c) := by
  obtain ⟨k,code,h⟩ := mesh R3 1 pc
  have pick (i : Fin k) : ∃ B, ∀ X, ‖X‖ = 1 → code X = i → ‖B-X‖ ≤ c := by
    by_cases w : ∃ Y : R3, ‖Y‖ = 1 ∧ code Y = i
    · obtain ⟨Y,y,v⟩ := w
      exact ⟨Y,fun X x u => (h _ _ y.le x.le (v.trans u.symm)).le⟩
    exact ⟨0,fun X x u => (w ⟨X,x,u⟩).elim⟩
  choose B w using pick
  exact ⟨k,⟨code,B,fun X x => w _ X x rfl,fun _ _ x y u => (h _ _ x.le y.le u).le⟩⟩

abbrev Code (k : ℕ) := Fin k × Fin k × Bool

def count (k : ℕ) := k*(k*2)

theorem volume (k : ℕ) : Fintype.card (Code k) = count k := by
  simp [Code,count]

end
end Voronoi.LocalTilt
