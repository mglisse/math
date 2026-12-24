import Voronoi.Span.Normals

/-!
# Selecting similar directions of travel
-/

namespace Voronoi.Span

open Finset Exponent Exponent.Count Nearest Budget Orders Short
open scoped Classical
noncomputable section

variable {μ : Tier.Basis}
variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j : Finset S.label} {N O Z X Y U : R3} {c δ ε η J L R K T D : ℝ}
variable {b n m q k h : ℕ} {P : Angles χ} {f g x y : ℕ → ℕ} {V : ℕ → Motion χ}
open Tier
attribute [local instance] Exposure.geometry
open Breadth Travel Transverse ContactOrder

theorem limited (pv : Current.Profile μ V) (pz : Rate μ 0 P.labels) (u : Setup c ε η J)
    (low : 100*c ≤ (P.atQ 0).δ) :
    Guard.Bound (χ:=χ) (fun S => ∃ T D a t, Window (P.atQ 0) S T D c a t) (Rate μ 2) := by
  refine Paths.by_direction (Span.directed pv pz u low) u.pos u.cap ?_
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
end Voronoi.Span
