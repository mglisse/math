import Voronoi.Plot.Touch

/-!
# Separation of fine and coarse cells
-/

namespace Voronoi.Plot

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N O Z X Y U V : R3} {d r c θ τ ε δ σ A B C D E T K M R ρ κ η J L : ℝ}
variable {n l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ}
variable {a t : Finset S.label → ℝ} {I : Finset (Finset S.label)}
open Breadth Paths ShortPairs
variable {e e' : Bool} {B₁ B₂ : Site R3} {D₀ : R3} {α β γ : ℝ}
open Tickets
variable {R₀ : Trio (Finset S.label) S.label}
variable {p : Parameters χ} {o : ℤ}
variable {f : Model S p} {b : Frame R3} {g : Canopy.Net R3}
open SpatialTree
variable {s : Scene f} {j₀ j₁ : ℤ}

namespace Scene
variable (s : Scene f)

theorem low (m : i ∈ S.M) :
    10^20*(s.fine i).radius ≤ S.d i ∧ S.d i ≤ (16*10^20)*(s.fine i).radius := by
  have z := s.lower m false
  unfold Model.mid at z
  constructor <;> linarith only [z.1,z.2.1]

theorem apart (mi : i ∈ S.M) (mj : j ∈ S.M) (h : s.coarse i ≠ s.coarse j)
    (same : s.W i = s.W j) : 100*(s.coarse i).radius < dist (f.pos i) (f.pos j) := by
  have v := s.cells.coarse i mi j mj same h
  change (10^24-4)*Ticks.pow16 (s.W i) < _ at v
  rw [←s.basic mi] at v
  linarith only [v,(s.coarse i).pos]

theorem apart_fine (mi : i ∈ S.M) (mj : j ∈ S.M) (h : s.fine i ≠ s.fine j)
    (same : Model.lower (S:=S) i = Model.lower (S:=S) j) :
    100*S.d i < dist (f.pos i) (f.pos j) := by
  have v := s.cells.fine i mi j mj same h
  rw [←s.lo mi] at v
  linarith only [v,(s.low mi).2,(s.fine i).pos]

include s in
theorem separated (mi : i ∈ S.M) (mj : j ∈ S.M)
    (h : Model.lower (S:=S) i < Model.lower (S:=S) j) :
    10^6 * S.d i < S.d j := by
  have z : Model.lower (S:=S) i + 16 ≤ Model.lower (S:=S) j := s.cells.sparse _ mi _ mj h
  have l := Model.middle mi
  have r := Model.middle mj
  have c : (10:ℝ)^6 ≤ Ticks.pow16 6 := by norm_num [Ticks.pow16]
  apply Ticks.jump (S.positive_d _ mi) (S.positive_d _ mj) c
  change 6 + Model.diam (S:=S) i < Model.diam (S:=S) j
  omega

theorem matching (mi : i ∈ S.M) (mj : j ∈ S.M) (e : s.fine i = s.fine j) :
    Model.lower (S:=S) i = Model.lower (S:=S) j :=
  Ticks.strict.injective ((s.lo mi).symm.trans ((congrArg Node.radius e).trans (s.lo mj)))

theorem first_contact (m : i ∈ S.M) :
    10^10*f.len i ≤ (s.fine i).radius := by
  have l : (10:ℝ)^14 * f.len i ≤ f.height i :=
    (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 10) (by decide : 14 ≤ 220)) (f.pl m).le).trans (f.tiny m).le
  have b := f.over_height m
  unfold Model.mid at b
  linarith only [l,b,(s.low m).2,f.pl m]

theorem in_fine (mi : i ∈ S.M) (mj : j ∈ S.M) (h : s.fine i = s.fine j) :
    dist (f.pos i) (f.pos j) ≤ 4*(s.fine i).radius :=
  s.within mi mj (s.contains ..) (h.le.trans (s.contains ..))

theorem in_coarse (mi : i ∈ S.M) (mj : j ∈ S.M) (h : s.coarse i = s.coarse j) :
    dist (f.pos i) (f.pos j) ≤ 4*(s.coarse i).radius :=
  s.within mi mj (s.contains ..) (h.le.trans (s.contains ..))

end Scene

end
end Voronoi.Plot
