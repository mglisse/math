import Voronoi.FreeTravel.Caps

/-!
# Choosing one cap of oriented site directions
-/

namespace Voronoi.FreeTravel

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder Breadth Tier
open scoped Classical
noncomputable section

variable {d n m b h : ℕ} {S : Sample R3 (some d)}
variable {i j : Finset S.label} {I : Finset (Finset S.label)}
variable {a t : Finset S.label → ℝ} {x y : S.label}
variable {U N : R3} {c ε η J H D K R M θ : ℝ} {f g : ℕ → ℕ}

theorem direction (u : Setup c ε η J)
    (p : Guard.Bound (χ:=some d) (Directed M c) (Rate .height 1)) :
    Guard.Bound (χ:=some d) (fun S => ∃ T D a t, Pressure S M c T D a t) (Rate .height 1) := by
  obtain ⟨K,r⟩ := Paths.direction_cost (χ:=some d) u.pos u.cap
  obtain ⟨f,s,h⟩ := p
  refine ⟨_,(Rate.const K).mul s,r (f:=f) h ?_⟩
  rintro S ⟨T,D,a,t,v⟩
  refine ⟨a,t,v.toMeasurements,v.small,?_⟩
  intro I sub N e near _ h
  refine ⟨T,D,a,t,N,⟨(v.toMeasurements.sub sub).face N,v.pos,v.cost,
    fun _ m => v.short _ (sub m),fun _ m => v.small _ (sub m),fun _ m => v.time _ (sub m)⟩,
      ⟨e,?_⟩,h⟩
  intro i m x k
  let V := ((S.L x).face N).u
  change 3 ≤ 4*inner ℝ N V
  have z := real_inner_le_norm N (N-V)
  rw [inner_sub_right,real_inner_self_eq_norm_sq,e,norm_sub_rev] at z
  have w : ‖V-N‖ ≤ c/2 := near i m x k
  linarith only [w,z,u.tiny]

end
end Voronoi.FreeTravel
