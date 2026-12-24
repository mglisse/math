import Voronoi.Climb.Pairs

/-!
# The two starting levels for the short pair
-/

namespace Voronoi.Climb

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N O Z X Y U V : R3} {d r c θ τ ε δ σ A B C D E T K M R ρ κ η J L : ℝ}
variable {n l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ}
variable {a t : Finset S.label → ℝ} {I : Finset (Finset S.label)}
open Breadth Paths ShortPairs
variable {e e' : Bool} {B₁ B₂ : Site R3} {D₀ : R3} {α β γ : ℝ}
open Tickets
variable {R₀ : Trio (Finset S.label) S.label}
open SpatialTree Voronoi.Plot
variable {p : Plot.Parameters χ} {o : ℤ}
variable {f : Model S p} {b : Frame R3} {g : Canopy.Net R3}
variable {s : Scene f} {j₀ j₁ : ℤ}
variable {w w' : s.Cell → ℕ} {h F n₁ n₂ D₁ D₂ : ℕ}
variable {B₀ : Stations.Data S.label} {π : ℕ → ℕ} {M₀ D₃ : ℕ}
variable {q₁ : Finset S.label → s.Cell} {d₁ : Finset S.label → ℝ}

def short (f : Model S p) (i : ↥S.M) := ({f.R.x i,f.R.y i} : Finset S.label)
def sign (s : Scene f) (_ _ : S.label) := s.signed.sense s.signed.first

theorem ordered (s : Scene f) (m : i ∈ S.M) {a : S.label × S.label}
    (l : a ∈ two (short f ⟨i,m⟩)) :
    a = (f.R.atEnd s.signed.first i,f.R.atEnd (!s.signed.first) i) := by
  have t := s.signed.order i m
  have v := (mem_two.mp l).2.2
  rcases ends l with rfl|rfl <;> cases b : s.signed.first
  · rfl
  · rw [b] at t
    exact (v.not_ge (le_of_lt t)).elim
  · rw [b] at t
    exact (v.not_ge (le_of_lt t)).elim
  rfl

structure Path (s : Scene f) (q₁ : Finset S.label → s.Cell)
    (d₁ : Finset S.label → ℝ) : Prop where
  low : ∀ i ∈ S.M, q₁ i ≤ s.bottom i
  fine : ∀ i ∈ S.M, Model.mid (S:=S) i ≤ d₁ i
  large : ∀ i ∈ S.M, d₁ i ≤ S.d i
  close : ∀ i ∈ S.M, ∀ e : Bool, (q₁ i).Near 32 (d₁ i) (S.Q i (f.R.atEnd e i))

theorem below (m : i ∈ S.M) : Model.mid (S:=S) i ≤ S.d i := by
  unfold Model.mid
  exact div_le_self (S.positive_d _ m).le (by norm_num)

theorem low (s : Scene f) : Path s s.fine (Model.mid (S:=S)) :=
  ⟨fun _ m => (s.chain m).2.1,fun _ _ => le_rfl,fun _ m => below m,fun _ m => s.lower m⟩

theorem high (s : Scene f) : Path s s.middle S.d :=
  ⟨fun _ m => (s.chain m).2.2.1.trans (s.chain m).2.1,fun _ m => below m,fun _ _ => le_rfl,
   fun _ m e => s.mark m (f.roles.both m e).left⟩

theorem Path.entry (a : Path s q₁ d₁) (m : i ∈ S.M) (e : Bool)
    (v : e = s.signed.first) :
    Leaps.Entry S f.a d₁ s.signed.frame (sign s) i (f.R.atEnd e i) (f.R.atEnd (!e) i) := by
  refine ⟨f.roles.both m e,?_,(f.over_height m).trans (a.fine _ m),a.large _ m,?_,
    by subst e; exact s.signed.sign _ m _,tiny f m e⟩
  · rw [chord]
    exact f.origin m
  rw [chord]
  exact (square f m).trans (pow_le_pow_left₀
    (div_pos (S.positive_d _ m) (by norm_num)).le (a.fine _ m) _)

theorem Path.trails (a : Path s q₁ d₁) :
    Leaps.Trails S f.a d₁ s.signed.frame (sign s) (short f) Subtype.val
      (fun i => q₁ i.val) (fun i => s.bottom i.val) := by
  refine ⟨fun i => a.low _ i.property,?_,?_,?_⟩
  · intro i e m
    rw [ordered s i.property m]
    exact a.entry i.property _ rfl
  · intro i e m
    rw [ordered s i.property m]
    exact a.close _ i.property _
  intro i e m z eq
  rw [ordered s i.property m] at eq ⊢
  rw [chord]
  rcases eq with rfl|rfl <;> exact s.short i.property _

end
end Voronoi.Climb
