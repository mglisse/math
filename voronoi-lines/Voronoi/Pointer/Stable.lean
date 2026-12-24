import Voronoi.Pointer.Arrival

/-!
# Ordinary and forced motion in the stable range
-/

namespace Voronoi.Pointer

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {depth₀ : ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y z : S.label}
variable {N O Z X Y U : R3} {d r c θ τ ε δ σ A B C D E T K M R ρ κ η J L : ℝ}
variable {n l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ}
variable {a t : Finset S.label → ℝ} {I : Finset (Finset S.label)}
open Breadth Paths ShortPairs
variable {e e' : Bool} {B₁ B₂ : Site R3} {D₀ : R3} {α β γ : ℝ}
open Tickets
variable {R₀ : Trio (Finset S.label) S.label}
open SpatialTree Voronoi.Plot
variable {p : Plot.Parameters χ} {o : ℤ}
variable {f : Model S p} {g : Canopy.Net R3}
variable {s : Scene f} {j₀ j₁ : ℤ}
variable {w w' : s.Cell → ℕ} {F n₁ n₂ D₁ D₂ : ℕ}
variable {B₀ : Stations.Data S.label} {π : ℕ → ℕ} {M₀ D₃ : ℕ}
variable {q₁ : Finset S.label → s.Cell} {d₁ : Finset S.label → ℝ}
variable {V : Motion χ}
open Plot.Model
local notation "D₀[" i "]" => Model.diam (S:=S) i
variable {E₀ : Finset (S.label × S.label)} {A₀ : Fin n → E₀ → Finset S.label}
variable {r₀ r₁ : Fin n} {a₀ a₁ : ↥E₀}
open Dial
open Batch Propagation
variable {b : Frame R3} {zone : Zone} {α₁ ε₁ ε₂ γ₁ γ₂ ξ₁ t₁ t₂ : ℝ}
variable {h N L₀ K₀ B k : ℕ} {u v : ℕ → ℕ}
variable {r₁' : Finset S.label → s.Cell} {J₁ : Finset (Finset S.label)}
variable {name : Finset S.label → ℕ}

theorem accurate (x : Setting f I .stable b ε) (sub : I ⊆ S.M) (a : i ∈ I)
    (mj : j ∈ S.M) (h : f.R.atEnd e i = f.R.atEnd e j) (z : Uses f .stable i)
    (lo : 10^16*angle f i ≤ α) (hi : α ≤ 10^60*theta f i)
    (u : delta f e i j ≤ 2*α)
    {hard : Prop} (extra : hard → ∃ γ, Strong f b e (sub a) (slope f i α) γ ∧
      0 ≤ γ*step f e b i j ∧ α ≤ 3*delta f e i j) :
    Test f e (sub a) j (slope f i α) (orient ε e) hard (S.r j * (2*α)) := by
  have t := stable (sub a) z lo hi e
  have c := t.scale (pair f (sub a) e).tie (wd f (sub a) e)
  have v := t.directed (A:=later f e mj h) (by rwa [later_turn]) (unit x.sign e)
    (by rw [ratio]; exact x.reads (by decide) i a e)
  have p := c.apply_test (hard:=hard) (unit x.sign e) (later_safe mj h) v (t.reach_le _)
  rw [slope_eq] at c
  simp only [slope_eq,measure,later_q] at p
  apply p
  intro r
  obtain ⟨γ,q,o,l⟩ := extra r
  rw [←measure f (sub a) e]
  apply c.force (cap f (sub a) e x.caps) (later_cap mj h x.caps) q.wide q.actual q.direction
  · rw [later_pole]
    exact o
  rw [←slope_eq f (sub a) e]
  exact t.big (by rwa [later_turn])

end
end Voronoi.Pointer
