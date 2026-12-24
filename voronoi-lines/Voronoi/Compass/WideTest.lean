import Voronoi.Compass.Wide

/-!
# The wide path test on a family without a covering relation
-/

namespace Voronoi.Compass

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
open Duo
variable {q₀ t₀ r₂ : Finset S.label → s.Cell}
variable {step : Finset S.label → Finset S.label → Prop}
variable {h : ℕ}
variable {c₀ : Settings p}

theorem uncovered (u : Shelter.Clean f) (mi : i ∈ S.M) (mj : j ∈ S.M)
    (a : f.R.short i = f.R.short j) (b : Guard.band S i = Guard.band S j)
    (h : s.fine i ≤ s.bottom j) (d : Wide s i j) :
    f.t j/100 ≤ S.r j*delta f false i j := by
  by_contra! p
  have v : 10*dist (f.pos i) (f.pos j) ≤ S.d i := by
    rw [dist_comm]
    exact small mi mj h false
  exact u i mi j mj ⟨a,b,d.gap mi mj,by
    linarith only [v,d.size mi mj,Shelter.late f mi,fine s mj,S.positive_d _ mi],
    by linarith only [p]⟩

theorem wide_step (u : Shelter.Clean f) (mi : i ∈ S.M) (mj : j ∈ S.M)
    (a : f.R.short i = f.R.short j) (h : s.fine i ≤ s.bottom j) (d : Wide s i j) :
    AtLeast s (s.fine i).radius i j := by
  have v := (fine s mi).trans (Shelter.late f mi)
  have w := (d.size mi mj).trans_le ((fine s mj).trans (Shelter.late f mj))
  have g := examine mi mj a h
  rcases lt_trichotomy (Guard.band S i) (Guard.band S j) with l|l|l
  · have r : S.r i ≤ S.r j := by linarith only [Dial.band f mi mj l,S.positive_r _ mi]
    exact enough s mi a r v (fun e => (g e).band s l)
  · apply both s mi mj g (same mj mi l.symm) v _ _ _ (uncovered u mi mj a l h d)
    · linarith only [w,f.pt mi]
    · rw [Dial.base f mi]
      linarith only [w,f.pt mi]
    linarith only [Dial.short f mj,Shelter.late f mj,f.pl mj]
  have z : Watch f false j i (S.d j) := by
    refine ⟨mj,mi,common a.symm false,le_rfl,?_⟩
    rw [dist_comm]
    linarith only [(g false).shift,d.size mi mj,Shelter.late f mi,fine s mj,S.positive_d _ mi]
  apply (Dial.reverse s (g false) z _ l).elim
  rw [Dial.base f mi]
  linarith only [w,f.pt mi]

theorem wide_test (s : Scene f) (u : Shelter.Clean f) :
    Test (s:=s) S.M s.fine (Wide s) := by
  refine ⟨Subset.rfl,fun _ m => (fine s m).trans (Shelter.late f m),?_,?_⟩
  · intro i mi j mj _ _ b _ _
    exact wide_step u mi mj b.pair b.low b.add
  intro i mi j mj k _ b d
  rw [max_eq_left (fine s mi),Dial.base f mi]
  exact (Wide.size b.add mi mj).le.trans (s.net.f.grow (Node.higher d.high.le))

def WideTest (p : Plot.Parameters χ) (F h n : ℕ) :=
  ∀ {S : Sample R3 χ} {f : Model S p} (s : Scene f) {w w' : s.Cell → ℕ},
    levels S.n = h → Branches.Walks w w' → Shelter.Clean f →
    Depot.PathTest S.M s.wide s.fine s.bottom f.R.short w w' h F n

theorem wide (p : Plot.Parameters χ) (F : ℕ) (pz : Agreement.Bound (depth₀+1) p.angles.labels) :
    Needle.Uniform (WideTest p F) (Agreement.Bound depth₀) := by
  obtain ⟨g,b,z⟩ := paid p F pz
  exact ⟨g,b,fun h n l _ _ s _ _ a o d => path (z _ _ l) a o (wide_test s d)⟩

end
end Voronoi.Compass
