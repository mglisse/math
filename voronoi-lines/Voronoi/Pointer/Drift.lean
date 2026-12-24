import Voronoi.Pointer.Range

/-!
# Applications in both directions for small readings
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

def Test (f : Model S p) (e : Bool) (mi : i ∈ S.M) (j : Finset S.label) (K ε : ℝ)
    (hard : Prop) (D : ℝ) :=
  Applies (ball f e mi) (site f (!e) i) (allowance f i K) ε hard (point f e j) D

def Strong (f : Model S p) (b : Frame R3) (e : Bool) (mi : i ∈ S.M) (K γ : ℝ) :=
  Steering.Strong b (ball f e mi) (site f (!e) i) (f.width i) K γ

def step (f : Model S p) (e : Bool) (b : Frame R3) (i j : Finset S.label) :=
  Steering.coord b (pole f e j) - Steering.coord b (pole f e i)

theorem low (x : Setting f I .low b ε) (mi : i ∈ S.M) (mj : j ∈ S.M)
    (a : i ∈ I) (h : f.R.atEnd e i = f.R.atEnd e j)
    (z : |γ| = 1) (w : 0 ≤ γ*step f e b i j)
    (l : 8 * normed f i ≤ delta f e i j) :
    Test f e mi j (f.sigma i) (γ*orient ε e) False (S.r j * delta f e i j) := by
  let A := later f e mj h
  have g : Steering.Directed (ball f e mi) A (site f (!e) i) (f.sigma i) (γ*orient ε e) := by
    rw [←partner f i e]
    apply Steering.narrow (cap f mi _ x.caps) (later_cap mj h x.caps) (sharper f mi e)
      (unit x.sign e) (x.points _ a e) z
    · rw [later_pole]
      exact w
    rw [ratio,partner,later_turn,←mul f mi,mul_left_comm]
    exact mul_le_mul_of_nonneg_left l (f.ps mi).le
  have k := Steering.travel (ball f e mi) A (site f (!e) i) (f.ps mi)
  have p := (scale f mi e).ordinary (by rw [abs_mul,z,unit x.sign,one_mul]) (later_safe mj h) g k
  unfold A at p
  rw [measure,later_q,later_turn] at p
  exact p

end
end Voronoi.Pointer
