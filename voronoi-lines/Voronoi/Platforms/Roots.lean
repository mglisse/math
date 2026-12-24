import Voronoi.Dates.Tail
import Voronoi.Platforms.Cost

/-!
# Using the two spatial keys directly at the roots
-/

namespace Voronoi.Platforms

open Finset Exponent Exponent.Count Nearest Budget Orders Short
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {S : Sample R3 χ} {P : Angles χ} {V : ℕ → Motion χ}
variable {q k b m h n : ℕ} {J K γ ρ η δ R H c C A B M : ℝ}
variable {x y f g : ℕ → ℕ} {u v : ℕ → ℕ → ℕ}
variable {T U W : Sample R3 χ → Prop}
open Transverse
open Tier (Cost Rate)
attribute [local instance] Exposure.geometry
open Breadth Paths Stations
variable {ε : ℝ} {D : ℕ}

theorem roots (pv : Current.Profile .height V) (pz : Tier.Rate .height 0 P.labels) (p₀ : Setup c ε η J)
    (test : ∀ h, AngleTest (χ:=χ) c (x h) (u h)) (a : Tier.Rate .height 1 x) (t : Tier.Rate .height 2 (fun h => u h h)) :
    Guard.Bound (χ:=χ) (Roots P c ε η J) (Tier.Rate .height 2) := by
  obtain ⟨M,q⟩ := Paths.spacing 2 p₀.pe
  obtain ⟨m,b,g,l,w,travel⟩ := Road.inner pv pz
  refine Dates.spatial R3 R3 pv m (R:=M) (J:=Road.gap P)
    (steps pv a) l (cost pv a t) w ?_
  rintro S ⟨B,h,leaf⟩
  have task := h.tasks (V (levels S.n)) (test (levels S.n)) q
  refine ⟨id,B.size,⟨task.toGauge,task.local_test,task.terminal⟩,?_⟩
  intro I sub O band fit
  rcases I.eq_empty_or_nonempty with rfl|ne
  · exact ⟨fun _ => 0,fun _ e => (notMem_empty _ e).elim,
      fun _ l ne => (ne.mono l).ne_empty rfl |>.elim⟩
  obtain ⟨D,T,U,eq,r⟩ := leaf I sub band ne
  refine Road.shift P (S.within I sub) r travel (O:=O) ?_
  intro j mj y hy
  rw [← eq _ mj]
  exact fit _ mj _ hy

end
end Voronoi.Platforms
