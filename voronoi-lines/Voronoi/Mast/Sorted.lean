import Voronoi.Mast.Mode

/-!
# Separating the ranges of H with six colors
-/

namespace Voronoi.Mast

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
open Bend (Small reach)
variable {name : Finset S.label → ℕ} {I₁ : Finset (Finset S.label)}

structure Sorted (f : Model S p) (I : Finset (Finset S.label)) (name : Finset S.label → ℕ) :
    Prop extends Names f I name where
  mode : ∃ t, ∀ i ∈ I, Mode f i t
  parity : ∀ i ∈ I, ∀ j ∈ I, name i%2 = name j%2

theorem sorted (u : Names f I name) :
    Sight.Select I 6 (fun J => Sorted f J name) := by
  choose t v using mode f
  let c (i) : Option Bool × Fin 2 := (t i,⟨name i%2,Nat.mod_lt _ (by decide)⟩)
  have size := card_le_univ (I.image c)
  apply Sight.select (size.trans (by simp))
  rintro J j ⟨i,m⟩ h
  refine ⟨u.subset j,⟨t i,?_⟩,?_⟩
  · intro l b
    have z : t i = t l := congrArg Prod.fst (h _ m _ b)
    rw [z]
    exact v _
  intro l b k y
  exact congrArg (fun r : Option Bool × Fin 2 => r.2.val) (h _ b _ y)

namespace Sorted
variable (b : Sorted f I name)
include b

theorem subset (j : I₁ ⊆ I) : Sorted f I₁ name := by
  obtain ⟨t,v⟩ := b.mode
  exact ⟨b.toNames.subset j,⟨t,fun _ m => v _ (j m)⟩,fun _ m _ n => b.parity _ (j m) _ (j n)⟩

theorem order : (∀ ⦃i⦄, i ∈ I → ∀ ⦃j⦄, j ∈ I → f.R.short i = f.R.short j →
    name i < name j → f.H i < f.H j) ∨
    (∀ ⦃i⦄, i ∈ I → ∀ ⦃j⦄, j ∈ I → f.R.short i = f.R.short j →
    name i < name j → f.H j < f.H i) := by
  have v ⦃i⦄ (m : i ∈ I) ⦃j⦄ (n : j ∈ I) (a : f.R.short i = f.R.short j)
      (l : name i < name j) := b.apart m n a (by have := b.parity _ m _ n; omega)
  obtain ⟨_|⟨_|_⟩,u⟩ := b.mode
  · exact .inl fun _ m _ n a l => far (b.sub m) (b.sub n) (u _ m) (v m n a l)
  · exact .inl fun _ m _ n a l => direct (b.sub m) (b.sub n) a (u _ n) (v m n a l)
  exact .inr fun _ m _ n a l => reversed (b.sub m) (b.sub n) (b.small _ m)
    a (u _ m) (u _ n) (v m n a l)

theorem separate (mi : i ∈ I) (mj : j ∈ I) (mk : k ∈ I) (ml : l ∈ I)
    (a : f.R.short i = f.R.short j) (c : f.R.short i = f.R.short k)
    (d : f.R.short i = f.R.short l) (v : name i = name k) (u : name j = name l)
    (h : f.H l < f.H i) (g : f.H k < f.H j) : name i = name j := by
  rcases b.order with y|y
  · have v₁ : ¬name i < name l := fun w => h.not_ge (y mi ml d w).le
    have v₂ : ¬name j < name k := fun w => g.not_ge (y mj mk (a.symm.trans c) w).le
    omega
  have v₁ : ¬name l < name i := fun w => h.not_ge (y ml mi d.symm w).le
  have v₂ : ¬name k < name j := fun w => g.not_ge (y mk mj (c.symm.trans a) w).le
  omega

end Sorted

end
end Voronoi.Mast
