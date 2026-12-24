import Voronoi.Partner.Order

/-!
# The angular test on a repeated long pair
-/

namespace Voronoi.Partner

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {depth₀ : ℕ}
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
open Rings

/-- Equation (19), in the form needed for the angular order.
The logarithmic bound allows for rounding of all three levels. -/
structure Facts (f : Model S p) (I : Finset (Finset S.label)) (O : R3) (big : Bool) : Prop
    extends Place f I O where
  compare : ∀ ⦃i⦄, i ∈ I → ∀ ⦃j⦄, j ∈ I → ∀ {e}, f.R.long e i = f.R.long e j →
    ∀ {K}, Cap p (K+2) →
    dist (normalAt f i) (normalAt f j) ≤ K * max (error f big i) (error f big j) →
      Guard.band S i = Guard.band S j ∧
        Ticks.tick (error f big j) ≤ Ticks.tick (error f big i)+12

theorem Facts.sub (a : Facts f I O big) (j : I₁ ⊆ I) : Facts f I₁ O big :=
  ⟨a.toPlace.sub j, fun _ m _ n => a.compare (j m) (j n)⟩

theorem facts (v : Place f I O)
    (b : (big = true ∧ (∀ i ∈ I, Big f i) ∧ Aligned f I) ∨
      big = false ∧ ∀ i ∈ I, Peak.Extra f i) :
    Facts f I O big := by
  refine ⟨v,?_⟩
  intro i mi j mj e z K k y
  have a := Rings.close (v.mem mi) (v.mem mj) z k y
  have h : Guard.band S i = Guard.band S j := by
    rcases b with ⟨rfl,u,g⟩|⟨rfl,u⟩
    · exact band a v mi mj u g
    exact le_antisymm (a.symm.extra v mj mi (u _ mj)) (a.extra v mi mj (u _ mi))
  exact ⟨h,similar a.calm h big⟩

/-- The extra comparison, diameter bands and signs of the short
chord have all been used by the time the last count begins. -/
def Supply (f : Model S p) (I : Finset (Finset S.label)) (big : Bool)
    (tag : Finset S.label → κ₁) :=
  (big = true ∧ ∀ i ∈ I, Big f i) ∨
    big = false ∧ (∀ i ∈ I, Small f i) ∧
      Knows I (fun i => (f.R.short i,tag i)) (Guard.band S)

theorem reduce (v : Place f I O) (u : Peak.Kind f I tag) :
    Sight.Select I 16 (fun J => ∃ big, Facts f J O big ∧ Supply f J big tag) := by
  rcases u with h|⟨y,z⟩
  · apply (select f I).map
    intro J j _ l
    have d : ∀ i ∈ J, Big f i := fun _ m => h _ (j m)
    exact ⟨true,facts (v.sub j) (.inl ⟨rfl,d,l⟩),.inl ⟨rfl,d⟩⟩
  exact Sight.Select.one ⟨false,facts v (.inr ⟨rfl,fun _ m => (y _ m).2⟩),
    .inr ⟨rfl,fun _ m => (y _ m).1,z⟩⟩ (by decide)

def Target (p : Plot.Parameters χ) (h n : ℕ) :=
  ∀ {S : Sample R3 χ} {f : Model S p} {κ₁ : Type} {tag : Finset S.label → κ₁} {O : R3}
    {I : Finset (Finset S.label)} {big}, levels S.n = h →
    Facts f I O big → Supply f I big tag →
    Sight.Tests f.R tag (Guard.band S) h n I

theorem sufficient (y : Needle.Uniform (Target p) (Agreement.Bound depth₀)) : Needle.Uniform (Rings.Target p) (Agreement.Bound depth₀) := by
  obtain ⟨d,a,v⟩ := y
  refine ⟨d,a,?_⟩
  intro h n l S f κ k O eq _ _ I t u
  apply (reduce u t).map
  rintro J _ _ ⟨b,w,z⟩
  exact v h n l eq w z

theorem result (V : Motion χ)
    (pv : ∀ b, Agreement.Bound depth₀ (V.price b)) (pz : Agreement.Bound (depth₀+1) p.angles.labels)
    (y : Needle.Uniform (Target p) (Agreement.Bound depth₀)) : Guard.Bound (χ:=χ) Needle.Three (Once.Cost depth₀) :=
  Rings.result V pv pz (sufficient y)

end
end Voronoi.Partner
