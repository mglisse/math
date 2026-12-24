import Voronoi.Iris.Chains

/-!
# Angular names cost at most twice the length of the normal lists
-/

namespace Voronoi.Iris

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

open Exponent.Spatial

theorem names (c : Grid f I q g m) (a : Condense.Prepared f I row n) :
    ∃ t : Finset S.label → Tag g, Chains f I g row t n := by
  obtain ⟨r,z,b⟩ := references c a
  obtain ⟨w,_,v⟩ := Node.walks g.f
  have p := Node.tree (f:=g.f) (packing (R3 × ℝ) 32).choose_spec
  refine ⟨Lanes.key I (twice row) r (cube g f), (Lanes.cheap p b _).trans
    (Nat.mul_le_mul_left _ z),fun i mi => ⟨r i,?_⟩,?_⟩
  · exact fun _ _ _ l => Lanes.shared b mi l
  intro i mi j mj k mk y u d r₁ r₂
  exact (Lanes.runs p v.left b (twice row) mi mk mj (Prod.ext u u)
    (Prod.ext y.symm y.symm) d (v.left.mono r₁) (v.left.mono r₂)).symm

variable {key : Finset S.label → Inset.Key s}
variable {t : Finset S.label → Tag g} {a : Bool → Finset S.label → Tag g}

structure Rows (s : Scene f) (I : Finset (Finset S.label)) (g : Canopy.Net R3)
    (key : Finset S.label → Inset.Key s)
    (t : Finset S.label → Tag g) (a : Bool → Finset S.label → Tag g)
    (K₀ L₀ : ℕ) : Prop where
  book : Inset.Book s I key K₀
  short : Chains f I g (Inset.row f key) t L₀
  long : ∀ e, Chains f I g (Condense.long s e) (a e) L₀

theorem rows (c : Grid f I q g m) (x : Inset.Lists s I key K₀ L₀) :
    ∃ t a, Rows s I g key t a K₀ L₀ := by
  obtain ⟨t,z⟩ := names c x.near
  choose a v using fun e => names c (x.far e)
  exact ⟨t,a,x.names,z,v⟩

end
end Voronoi.Iris
