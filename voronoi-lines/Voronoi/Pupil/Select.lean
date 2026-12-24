import Voronoi.Iris.Rows
import Voronoi.Encounter.Exit

/-!
# Choosing one mark for nearby directions on a short pair in a band
-/

namespace Voronoi.Pupil

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {depth₀ : ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y z : S.label}
variable {N O Z X Y U : R3} {d r θ τ ε δ σ A B C D E T K M R ρ κ η J L : ℝ}
variable {n l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ}
{I : Finset (Finset S.label)}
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
variable {h L₀ K₀ : ℕ} {u v : ℕ → ℕ}
variable {r₁' : Finset S.label → s.Cell} {J₁ : Finset (Finset S.label)}
variable {name : Finset S.label → ℕ}
open Pointer
variable {q : Finset S.label → R3} {A₁ A₂ : g.Cell}
variable {x₀ y₀ z₀ : ↥I} {R₁ : ↥I → ↥I → Prop}
variable {β₁ γ₁ : Type} {row : Finset S.label → β₁} {tag : Finset S.label → γ₁}
open Iris
variable {rep : Finset S.label → Finset S.label}
variable {a : Bool → Finset S.label → Tag g} {r : Finset S.label → β₁}

def Chosen (f : Model S p) (I : Finset (Finset S.label)) :=
  ∀ ⦃i⦄, i ∈ I → ∀ ⦃j⦄, j ∈ I → f.R.short i = f.R.short j →
    Guard.band S i = Guard.band S j → i ≠ j →
      theta f i + theta f j < 10^18 * delta f false i j

theorem Chosen.sub (a : Chosen f I) (j : J₁ ⊆ I) : Chosen f J₁ :=
  fun _ x _ y => a (j x) (j y)

structure Keys (f : Model S p) (I J : Finset (Finset S.label))
    (rep : Finset S.label → Finset S.label) : Prop where
  subset : J ⊆ S.M
  here : ∀ i ∈ I, rep i ∈ J
  pair : ∀ i ∈ I, f.R.short (rep i) = f.R.short i
  band : ∀ i ∈ I, Guard.band S (rep i) = Guard.band S i
  near : ∀ i ∈ I, 10^18 * delta f false (rep i) i ≤ 2*theta f i
  place : ∀ i ∈ I, 8 * dist (f.pos (rep i)) (f.pos i) ≤ S.d i

theorem choose (c : Batch.Data f I .stable n) :
    ∃ J ⊆ I, Chosen f J ∧ ∃ rep, Keys f I J rep := by
  let k i := (f.R.short i, Guard.band S i)
  obtain ⟨J,t,d,y⟩ := Views.greedy I k (pole f false) (fun i => theta f i/10^18)
    (fun _ x => div_nonneg (tp f (c.mem x)).le (by norm_num))
  refine ⟨J,t,?_,?_⟩
  · intro i mi j mj h u g
    have z := d i mi j mj (Prod.ext h u) g
    rw [dist_eq_norm] at z
    unfold delta
    linarith only [z]
  choose! rep l v _ w using y
  have pair (i) (mi : i ∈ I) := (Prod.mk.inj (v i mi)).1
  have band (i) (mi : i ∈ I) := (Prod.mk.inj (v i mi)).2
  have near (i) (mi : i ∈ I) : 10^18 * delta f false (rep i) i ≤ 2*theta f i := by
    rw [delta,←dist_eq_norm]
    linarith only [w i mi]
  refine ⟨rep,t.trans c.mem,l,pair,band,near,?_⟩
  intro i mi
  have m := t (l i mi)
  have z := Notches.stable c mi m (pair i mi).symm (by
    rw [Dial.flip]
    linarith only [near i mi,tp f (c.mem mi)])
  have h : 10000 * dist (f.pos (rep i)) (f.pos i) ≤ S.d i :=
    z.near (Dial.same (c.mem m) (c.mem mi) (band i mi)) false
  linarith only [h,S.positive_d _ (c.mem mi)]

end
end Voronoi.Pupil
