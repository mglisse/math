import Voronoi.Mast.Order

/-!
# Choosing the largest mark once for each short pair and band
-/

namespace Voronoi.Peak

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
open Mast
open Compass (Settings)
variable {c₀ : Settings p}
variable {name : Finset S.label → ℕ} {I₁ : Finset (Finset S.label)}
variable {F₀ : ℕ}
variable {τ₀ : Finset S.label → ℕ}
variable {a₃ : Fin n → Finset S.label}
variable {F₁ : Finset (S.label × S.label)}
variable {best : Finset S.label → Finset S.label}

def key (f : Model S p) (i : Finset S.label) := (f.R.short i, Guard.band S i)

structure Maxima (f : Model S p) (I : Finset (Finset S.label))
    (best : Finset S.label → Finset S.label) : Prop where
  fixed : Knows I (key f) best
  mem : ∀ i ∈ I, best i ∈ I
  same : ∀ i ∈ I, key f i = key f (best i)
  large : ∀ i ∈ I, S.d i ≤ S.d (best i)

theorem maxima (f : Model S p) (I : Finset (Finset S.label)) :
    ∃ best, Maxima f I best := by
  let k := key f
  have v (x) (m : x ∈ I.image k) : (cl I k x).Nonempty := by
    obtain ⟨i,u,rfl⟩ := mem_image.mp m
    exact ⟨i,Tickets.self _ u⟩
  choose! r u h using fun x m => exists_max_image (cl I k x) S.d (v x m)
  have z (i) (m : i ∈ I) := mem_cl.mp (u _ (mem_image_of_mem k m))
  exact ⟨r ∘ k,fun _ _ _ _ a => congrArg r a,fun _ m => (z _ m).1,
    fun _ m => (z _ m).2.symm,fun _ m => h _ (mem_image_of_mem k m) _ (Tickets.self _ m)⟩

namespace Maxima
variable (b : Maxima f I best)
include b

theorem band (v : Names f I name) (mi : i ∈ I) : Mast.Band f i (best i) :=
  ⟨v.sub mi,v.sub (b.mem _ mi),v.small _ mi,v.small _ (b.mem _ mi),
    congrArg Prod.fst (b.same _ mi),congrArg Prod.snd (b.same _ mi)⟩

theorem large_return (v : Names f I name) (u : Shelter.Clean f) (mj : j ∈ I)
    (r : Revisits.Comes I (Again f name) j) (x : ¬ Sentry.Seen s j) :
    990*f.q j < 1000*(D₀[best j]-D₀[j]) := by
  obtain ⟨i,mi,h⟩ := r
  have a : key f i = key f j := Prod.ext h.pair h.radius
  have l := b.large _ mi
  rw [b.fixed mi mj a] at l
  have z : D₀[i] ≤ D₀[best j] := Ticks.mono (S.positive_d _ h.mem) l
  by_contra! p
  apply x
  apply h.toBand.witness s u h.index _ (by omega)
  intro e
  linarith only [v.near mj mi h.pair.symm h.group.symm e,S.positive_d _ h.later]

end Maxima

end
end Voronoi.Peak
