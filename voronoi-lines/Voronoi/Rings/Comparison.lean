import Voronoi.Rings.Ratio

/-!
# A small angular change compared at either contact
-/

namespace Voronoi.Rings

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y z : S.label}
variable {N O Z X Y U : R3} {d r c θ τ ε δ σ A B C D E T K M R ρ κ η J L : ℝ}
variable {n l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ}
variable {I : Finset (Finset S.label)}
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
variable {κ₁ : Type} {tag : Finset S.label → κ₁} {h : ℕ}
variable {I₁ : Finset (Finset S.label)} {b : Option Bool}
open Bend
variable {big : Bool}

def normalAt (f : Model S p) := pole f false

theorem change (f : Model S p) (e big : Bool) (mi : i ∈ S.M) :
    dist (pole f e i) (normalAt f i) ≤ error f big i := by
  apply (le_div_iff₀ (S.positive_r _ mi)).mpr
  rw [mul_comm,dist_eq_norm]
  exact (Compass.switch f mi e false).trans (by
    linarith only [Dial.short f mi,above f big mi,f.pl mi])

structure Near (f : Model S p) (big e : Bool) (K : ℝ) (i j : Finset S.label) : Prop where
  mem : i ∈ S.M
  later : j ∈ S.M
  pair : f.R.long e i = f.R.long e j
  cap : Cap p K
  turn : delta f e i j ≤ K * max (error f big i) (error f big j)

theorem close (mi : i ∈ S.M) (mj : j ∈ S.M) (a : f.R.long e i = f.R.long e j)
    (g : Cap p (K+2))
    (v : dist (normalAt f i) (normalAt f j) ≤ K * max (error f big i) (error f big j)) :
    Near f big e (K+2) i j := by
  refine ⟨mi,mj,a,g,?_⟩
  unfold delta
  rw [←dist_eq_norm]
  have r := (change f e big mi).trans (le_max_left _ (error f big j))
  have s := (change f e big mj).trans (le_max_right (error f big i) _)
  linarith only [r,s,v,dist_triangle (pole f e i) (normalAt f i) (pole f e j),
    dist_triangle_right (normalAt f i) (pole f e j) (normalAt f j)]

namespace Near
variable (a : Near f big e K i j)
include a

theorem symm : Near f big e K j i := by
  refine ⟨a.later,a.mem,a.pair.symm,a.cap,?_⟩
  rw [Dial.flip,max_comm]
  exact a.turn

theorem cost : 10^10*S.r i * (K * error f big i) ≤ f.t i := by
  have v := direct f a.cap a.mem big
  have w := Bend.gap f a.mem (by cases big <;> decide : bound big < 1000)
  linarith only [v,w,Bend.pressure f a.mem,Bend.pos f i (bound big)]

theorem calm : Beam.Pair f e i j := by
  have p := S.positive_r _ a.mem
  have q := S.positive_r _ a.later
  refine ⟨a.mem,a.later,a.pair,?_⟩
  have v := mul_le_mul_of_nonneg_left a.turn (by positivity : 0 ≤ 10^10*S.r i*S.r j)
  rcases le_total (error f big j) (error f big i) with h|h
  · rw [max_eq_left h] at v
    linarith only [v,mul_le_mul_of_nonneg_left a.cost q.le,mul_pos p (f.pt a.later)]
  rw [max_eq_right h] at v
  linarith only [v,mul_le_mul_of_nonneg_left a.symm.cost p.le,mul_pos q (f.pt a.mem)]

theorem small (v : Place f I O) (mi : i ∈ I) (mj : j ∈ I) :
    S.r i * delta f e i j ≤ reach f i (bound big) := by
  apply (mul_le_mul_of_nonneg_left a.turn (S.positive_r _ a.mem).le).trans
  rcases le_total (error f big j) (error f big i) with h|h
  · rw [max_eq_left h]
    exact direct f a.cap a.mem big
  rw [max_eq_right h]
  exact mixed a.cap a.mem a.later (measure a.calm) (v.aspect mi mj a.calm) big

end Near

end
end Voronoi.Rings
