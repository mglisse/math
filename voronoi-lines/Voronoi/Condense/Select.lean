import Voronoi.Condense.Lift

/-!
# A fixed color uses each path at most once
-/

namespace Voronoi.Condense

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
open Batch Propagation
variable {b : Frame R3} {zone : Zone} {α₁ ε₁ ε₂ γ₁ γ₂ ξ₁ t₁ t₂ : ℝ}
variable {h L₀ K₀ : ℕ} {u v : ℕ → ℕ}
variable {r₁' : Finset S.label → s.Cell} {J₁ : Finset (Finset S.label)}
variable {name : Finset S.label → ℕ}
open Pointer Beacon
open Glint
variable {k₁ : Finset S.label → Finset S.label} {t₁' : Finset S.label → R3}

theorem post {α β γ ι : Type} (I : Finset ι) (e : ι → α × α) (q : ι → β) (g : β → γ) :
    units I e (g ∘ q) ≤ units I e q := by
  exact Knows.card (I:=I) (f:=fun i => (e i,q i)) (g:=fun i => (e i,(g ∘ q) i))
    fun _ _ _ _ b => congrArg (fun r => (r.1,g r.2)) b

theorem number (u : Points f I k₁) (a : Separated s I e) :
    I.card ≤ units I (f.R.long e) s.coarse + units I (f.R.long e) k₁ := by
  letI : DecidableEq S.label := Classical.typeDecidableEq _
  have n : units I (f.R.long e) (s.leaf ∘ k₁) ≤ units I (f.R.long e) k₁ :=
    post I (f.R.long e) k₁ s.leaf
  apply le_trans _ (Nat.add_le_add_left n _)
  apply charge (fun _ _ _ => Node.chain) (fun _ m => low s (u.mem m) (u.used _ m) (u.near _ m))
  intro i mi j mj d v A mem lt x y
  by_contra deny
  obtain ⟨c,z⟩ := a mi mj d v deny
  rcases mem_union.mp mem with g|g
  · obtain ⟨l,m,h⟩ := mem_image.mp g
    obtain ⟨w,rfl⟩ := Prod.mk.inj h
    exact child (u.mem mi) (u.mem mj) (u.used _ mi) (u.used _ mj) (u.mem m)
      c d (u.near _ mi) (u.near _ mj) w.symm lt x y z
  obtain ⟨l,_,h⟩ := mem_image.mp g
  obtain ⟨_,rfl⟩ := Prod.mk.inj h
  have r := leaf s (u.used _ mi) (u.used _ mj) x y
  exact Glint.one (u.mem mi) (u.mem mj) c d (u.near _ mi) (by rw [r]; exact u.near _ mj) z

end
end Voronoi.Condense
