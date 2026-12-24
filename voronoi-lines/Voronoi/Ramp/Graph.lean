import Voronoi.Ramp.Rows
import Voronoi.Horizon.Table

/-!
# Paying all long requests on repeated branches
-/

namespace Voronoi.Ramp

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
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
variable {w w' : s.Cell → ℕ} {h F n₁ n₂ D₁ D₂ : ℕ}
variable {B₀ : Stations.Data S.label} {π : ℕ → ℕ} {M₀ D₃ : ℕ}
variable {q₁ : Finset S.label → s.Cell} {d₁ : Finset S.label → ℝ}
variable {V : Motion χ}
open Plot.Model
local notation "D₀[" i "]" => Model.diam (S:=S) i
variable {E₀ : Finset (S.label × S.label)} {A₀ : Fin n → E₀ → Finset S.label}
variable {r₀ r₁ : Fin n} {a₀ a₁ : ↥E₀}
open Horizon
variable {W₀ : Chords.Table S m}

def pick (k : 3*m+1 ≤ n) (i : Fin m) : Fin n := ⟨3*i.val+1,by omega⟩

theorem skip (k : 3*m+1 ≤ n) {i j : Fin m} (t : i < j) :
    (pick k i).val+3 ≤ (pick k j).val := by
  unfold pick
  dsimp only
  omega

theorem hit (z : Horizon.Table S.M (f.R.long e) E₀ W₀) (h : edges E₀ x y) (i : Fin m) :
    S.Hit (W₀ i x y) x y := by
  have v := f.roles.long (z.mem h i) e
  have a : f.R.atEnd e (W₀ i x y) = x := congrArg Prod.fst (z.edge h i)
  have b : f.R.z (W₀ i x y) = y := congrArg Prod.snd (z.edge h i)
  rwa [a,b] at v

theorem bottom (z : Horizon.Table S.M (f.R.long e) E₀ W₀) (h : edges E₀ x y) (i : Fin m) :
    Tilted.scale S (W₀ i x y) x y = S.d (W₀ i x y) := by
  have v := f.roles.reach (z.mem h i) e
  have a : f.R.atEnd e (W₀ i x y) = x := congrArg Prod.fst (z.edge h i)
  have b : f.R.z (W₀ i x y) = y := congrArg Prod.snd (z.edge h i)
  rw [a,b] at v
  exact if_neg (not_lt.mpr v)

theorem graph (c : Climb.Setup p V) (b : Rows s e A₀ O T c.ratio)
    (k : 3*Powers.rows V c.steps+1 ≤ n) :
    Timeline.Cheap E₀ (Powers.cost V c.steps c.fee (levels S.n)) := by
  obtain ⟨B,h⟩ := Powers.prepare p.units f.group (Tilted.plan f.data.routes)
  obtain ⟨W,a,d⟩ := Horizon.read b.mem b.edge (pick k)
  have near ⦃x y⦄ (t : edges E₀ x y) (j) : 100*dist (S.Q (W j x y) x) O ≤ S.d (W j x y) := by
    rw [d t j]
    exact b.close (pick k j) (Nat.succ_pos _) ⟨_,t⟩
  have pin : TwoScales.Pinned S O (edges E₀) (fun i _ _ => S.d i) W c.ratio true := by
    refine ⟨fun _ _ t j => hit a t j,fun _ _ t j => near t j,?_,?_⟩
    · intro x y t j z l
      have u := hit a t j
      have g := (S.s.mark _ u.mem).spread _ (u.mem_of l) _ u.left
      change dist (S.Q (W j x y) z) (S.Q (W j x y) x) ≤ S.d (W j x y) at g
      linarith only [g,near t j,S.positive_d _ u.mem,
        dist_triangle (S.Q (W j x y) z) (S.Q (W j x y) x) O]
    intro x y u v l r i j g
    rw [d l,d r]
    exact (b.across (skip k g) _ _).1
  have spaced : Powers.Spaced S (Tilted.start f.t) (Tilted.scale S) (edges E₀) W := by
    intro i j g x y u v l r
    rw [bottom a r,d l,d r]
    exact (b.across (skip k g) _ _).2
  exact pay (Powers.blocks V h c.test (by linarith only [c.large]) c.gap le_rfl pin spaced)

end
end Voronoi.Ramp
