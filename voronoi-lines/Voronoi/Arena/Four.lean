import Voronoi.Arena.Match

/-!
# The number of necessary steps depends only on the exception count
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

def count (χ : Option ℕ) := patternFormat.count + Exposure.loss (χ.getD 0) 4

theorem Supply.four (v : Supply S f l z Ω Y₀)
    (y : Good Y₀ (fun _ _ _ _ _ => True)) (o : O ∈ Ω)
    (u : Axial.Windows patternFormat l z) (many : count (some h) ≤ n)
    (x : Path S f l z O (Axial.stat f Y₀.1 l) a b c d) : False := by
  have b : ({a,b,c,d} : Finset S.label).card ≤ 4 := by
    have r := card_insert_le a ({b,c,d} : Finset S.label)
    have t := card_insert_le b ({c,d} : Finset S.label)
    have k := card_insert_le c ({d} : Finset S.label)
    rw [card_singleton] at k
    omega
  obtain ⟨e,g⟩ := suborder (m:=patternFormat.count) (active f u O b) many
  exact (v.sub e).reject y o (u.sub e) le_rfl (x.sub e) g

end
end Voronoi.Arena
