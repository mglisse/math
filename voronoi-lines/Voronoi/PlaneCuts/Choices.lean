import Voronoi.PlaneCuts.Points

/-!
# Recording the order and the separator choice
-/

namespace Voronoi.PlaneCuts

open Finset Log Exponent Exponent.Nearest LiftedSlice ThomCuts
open scoped Classical
noncomputable section

variable {α β ι : Type} {v w : α → β} {S : Finset α} {x y : ℝ} {e f : α}
variable {n m k h : ℕ} {a : Layer v w R3} {R : ι → Layer v w R3}
variable {G : Gate R3} {A : β → Site R3} {s : β → Bool} {H : ι → ℝ}
variable {C : Choices (possible (n:=4)) n m}

variable [LinearOrder α]

/-- No common choice on different layers is assumed. -/
structure Menu {δ : Type} (p : ι → δ → ℝ) (H : ι → ℝ) (γ : Type) (m : ℕ) where
  entry : δ → γ → ℝ → ℝ
  code : ι → δ → γ
  value : ∀ i x, p i x = entry x (code i x) (H i)
  compare : ∀ x y c d, Changes m (fun u => entry x c u ≤ entry y d u)

def arg (v w : α → β) (G : Gate R3) (A : β → Site R3) (s : β → Bool)
    (x : α × α) (j : Bool) :=
  if j then problem v w G A s x.1 x.2 else problem v w G A s x.2 x.1

def index (C : Choices (possible (n:=4)) n m) (a : Layer v w R3) (p : α × α) :=
  if a.tracks.before p.1 p.2 then (true,chosen C a p.1 p.2) else (false,chosen C a p.2 p.1)

theorem read (C : Choices (possible (n:=4)) n m) (a : Layer v w R3) (p : α × α) :
    place C a p = C.cut (arg v w a.G a.A a.s p (index C a p).1) (index C a p).2 a.H := by
  by_cases b : a.tracks.before p.1 p.2 <;> simp [place,index,b,arg,point]

end
end Voronoi.PlaneCuts
