import Voronoi.Bend.Advance

/-!
# The large H case through acquisition of the narrow path
-/

namespace Voronoi.Bend

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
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
variable {a₁' b₁' : ℤ}

theorem test (q : I ⊆ S.M) (x : ∀ i ∈ I, Big f i) (free : Revisits.Free I (Back s)) :
    Compass.Test (s:=s) I s.coarse (fun i j => s.coarse j < s.narrow i) := by
  have step ⦃i⦄ (mi : i ∈ I) ⦃j⦄ (mj : j ∈ I)
      (b : Compass.Next (s:=s) s.coarse (fun i j => s.coarse j < s.narrow i) i j) :
      Step s i j :=
    ⟨⟨q mi,q mj,x _ mi,x _ mj,b.pair⟩,b.low,b.add,free mi mj⟩
  refine ⟨q,fun _ m => (s.short_travel (q m)).2,?_,?_⟩
  · intro i mi j mj k mk b d
    exact (step mi mj b).advance (step mj mk d)
  intro i mi j mj k mk b d
  rw [max_eq_right (s.scale (q mi)).le]
  have v := (s.coarse i).pos
  have a : Dial.cost f i (s.coarse i).radius ≤ bill s i :=
    Dial.mono f (q mi) v.le (by linarith only [v])
  have t := s.net.f.grow (Node.higher d.high.le)
  change (s.coarse j).radius ≤ (s.coarse k).radius at t
  linarith only [a,t,(step mi mj b).high_price,bill_pos s (q mi)]

theorem large_case (z : Compass.Paid p F n₀ n) (eq : levels S.n = n₀) (o : Branches.Walks w w')
    (q : I ⊆ S.M) (x : ∀ i ∈ I, Big f i) (u : Shelter.Clean f) :
    Revisits.Large I f.R s.narrow s.coarse s.bottom w w' (Sentry.Seen s) (Guard.band S)
      (Back s) n₀ F n := by
  refine ⟨fun _ m => (s.chain (q m)).2.2.2.2.2.2.1.trans
    (s.chain (q m)).2.2.2.2.2.1,local_back s I,?_,?_⟩
  · rintro j _ ⟨i,_,b⟩
    exact b.seen u
  intro J j free
  exact Compass.path z eq o (test (j.trans q) (fun _ m => x _ (j m)) free)

end
end Voronoi.Bend
