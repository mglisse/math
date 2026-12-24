import Voronoi.Peak.Target

/-!
# Joining the two regimes of the short chord
-/

namespace Voronoi.Peak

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
open Mast
open Compass (Settings)
variable {c₀ : Settings p}
variable {name : Finset S.label → ℕ} {I₁ : Finset (Finset S.label)}
variable {F₀ : ℕ}
variable {τ₀ : Finset S.label → ℕ}
variable {a₃ : Fin n → Finset S.label}
variable {F₁ : Finset (S.label × S.label)}
variable {best : Finset S.label → Finset S.label}
variable {κ₁ : Type} {tag : Finset S.label → κ₁} {h : ℕ}

theorem split (f : Model S p) (I : Finset (Finset S.label)) :
    Sight.Select I 2 (fun J => (∀ i ∈ J, Bend.Big f i) ∨ ∀ i ∈ J, Bend.Small f i) := by
  let col (i) := decide (Bend.Big f i)
  apply Sight.select ((card_le_univ (I.image col)).trans (by simp))
  rintro J _ ⟨t,m⟩ v
  by_cases a : Bend.Big f t
  · left
    intro i y
    have := v i y t m
    simpa [col,a] using this
  right
  intro i y
  have b : ¬Bend.Big f i := by simpa [col,a] using v i y t m
  exact le_of_not_ge b

/-- It suffices to obtain the angular tests on a single subfamily with
a common origin. The only parameter cost here is a factor of twelve. -/
theorem sufficient (pz : Agreement.Bound (depth₀+1) p.angles.labels)
    (y : Needle.Uniform (Target p) (Agreement.Bound depth₀)) (F : ℕ) :
    Needle.Uniform (Slide.Remaining p F) (Agreement.Bound depth₀) := by
  obtain ⟨d,a,v⟩ := (((y.and (Gain.paid p pz)).and (Compass.paid p F pz)).and (Needle.Uniform.fixed (Agreement.Bound depth₀) 12))
  refine ⟨d,a,?_⟩
  intro h n l S f s w w' eq ord price clean J j r K low fee
  obtain ⟨⟨⟨z,c⟩,q⟩,room⟩ := v h n l
  apply Sight.Select.mono (N:=6*2) _ room
  apply (split f J).next
  rintro I i _ (x|x)
  · exact Sight.Select.one (large z q eq ord price clean (i.trans j) x K) (by decide)
  obtain ⟨name,names,count⟩ := Mast.names (s:=s) (i.trans j) x (q:=r) (fun _ m => low _ (i m))
  apply (Mast.sorted names).map
  intro U k _ sorted
  exact small z c eq ord price clean sorted (by omega)
    ((Tickets.units_sub k _ _).trans (count.trans ((Tickets.units_sub i _ _).trans fee))) F

theorem result (V : Motion χ)
    (pv : ∀ b, Agreement.Bound depth₀ (V.price b)) (pz : Agreement.Bound (depth₀+1) p.angles.labels)
    (y : Needle.Uniform (Target p) (Agreement.Bound depth₀)) : Guard.Bound (χ:=χ) Needle.Three (Once.Cost depth₀) :=
  Slide.result V pv pz (sufficient pz y)

end
end Voronoi.Peak
