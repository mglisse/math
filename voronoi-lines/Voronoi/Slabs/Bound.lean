import Voronoi.Slabs.Intervals

/-!
# Counting groups on one physical short pair
-/

namespace Voronoi.Slabs

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {depth₀ : ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y z : S.label}
variable {N O Z X Y U : R3} {d r θ τ ε δ σ A B C D E T K M R ρ κ η J L : ℝ}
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
open Batch Propagation
variable {b : Frame R3} {zone : Zone} {α₁ ε₁ ε₂ γ₁ γ₂ ξ₁ t₁ t₂ : ℝ}
variable {h L₀ K₀ : ℕ} {u v : ℕ → ℕ}
variable {r₁' : Finset S.label → s.Cell} {J₁ : Finset (Finset S.label)}
open Pointer
variable {big : Bool} {N₁ R₁ : ℤ}
open Scalar
open Voyage
variable {name : Finset S.label → ℕ} {S₀ : Finset S.label → ℝ}

theorem long (mi : i ∈ S.M) (x : 10^100*basic f i ≤ S.d i) :
    10*basic f i ≤ limit S i := by
  unfold limit
  linarith only [x,S.positive_d _ mi]

theorem groups {q : Finset S.label → s.Cell} (u : I ⊆ S.M)
    (x : ∀ i ∈ I, 10^100*basic f i ≤ S.d i)
    (all : ∀ i ∈ I, ∀ j ∈ I, f.R.short i = f.R.short j)
    (v : ∀ i ∈ I, s.fine i ≤ q i ∧ q i ≤ s.bottom i) :
    ∃ n ≤ (I.image q).card, ∃ k, Offsets.Groups (basic f) (limit S) I 10 n k := by
  obtain ⟨r,l,p⟩ := Tickets.first I q (limit S)
  have w (i) (mi : i ∈ I) : ∃ t ∈ I.image (limit S ∘ r),
      basic f i ≤ t ∧ t ≤ limit S i := by
    obtain ⟨mj,b,z⟩ := p i mi
    exact ⟨_,mem_image_of_mem _ mi,contact (s:=s) (u mj) (u mi) (all _ mj _ mi)
      (x _ mj) ((v _ mj).1.trans (b.le.trans (v _ mi).2)),z⟩
  have y : (I.image (limit S ∘ r)).card ≤ (I.image q).card :=
    Knows.card fun _ m _ b h => congrArg (limit S) (l m b h)
  obtain ⟨n,d,k,g,_⟩ := Offsets.groups (by norm_num : (1:ℝ) ≤ 10)
    (fun _ m => long (u m) (x _ m)) (fun _ m => Pointer.positive f (u m)) _ w
  exact ⟨n,d.trans y,k,g⟩

end
end Voronoi.Slabs
