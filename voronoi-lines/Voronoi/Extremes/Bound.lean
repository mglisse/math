import Voronoi.Extremes.Single

/-!
# A bound for every number of logarithms
-/

namespace Voronoi.Extremes

open Finset Fast Homogeneous Cohesion Terminals
open scoped Classical
noncomputable section

variable {α β γ ι : Type} {S T E F G : Finset α} {P Q : α → α → Prop}
variable {W J I : Finset ι} {C : ι → α → α → Prop} {D : ι → α → ℕ}
variable {m n h d b k i M r : ℕ} {a : Bool} {V : Bool → α → β} {U : Bool → α → γ}
variable {e f g x y z : α} {c : α → ℕ} {j : ι}
variable {lo hi : Bool → α → α} {Y : Bool → α → Finset α} {L : Bool → Finset ι}
variable {δ : Type} {Z : Bool → α → δ}

open Agreement Log.Cut Log.Cut.Overlap

def layers (k r : ℕ) := required k (Pace.length r)
def size (r : ℕ) := tested (Pace.length r)
def cost (b r M : ℕ) := fee b (Pace.length r) (Pace.cost 1 r M)

theorem count [Fintype ι] (p : Safe V E W D (size r) k (Pace.length r) M)
    (many : layers k r < W.card) : Compression.ThinAt V E (cost (Fintype.card ι) r M) := by
  refine le_of_not_gt fun t => ?_
  obtain ⟨_,_,_,_,_,_,a,l⟩ := reduction p (card_le_univ _) many
    (d:=Pace.cost 1 r M) t
  exact l.not_ge (single a)

theorem loss_bound (b : ℕ) {f : ℕ → ℕ} (u : Bound r f) :
    Bound r (fun x => loss b (f x)) :=
  (Bound.const 2).mul ((((Bound.const 4).mul ((Bound.const _).mul u)).add
    (Bound.const 1)).pow _)

theorem successive (b n : ℕ) {f : ℕ → ℕ} (u : Bound r f) :
    Bound r (fun x => Terminals.cost b (f x) n) := by
  induction n with
  | zero => exact u
  | succ n ih => exact loss_bound b (ih.add (Bound.const 1))

theorem fee_bound (b h : ℕ) {f : ℕ → ℕ} (u : Bound r f) :
    Bound r (fun x => fee b h (f x)) :=
  loss_bound b (successive b _ ((Bound.const b).mul u))

theorem at_power (b r : ℕ) : Bound r (fun h => cost b (r+1) (2^h)) :=
  fee_bound b _ (Pace.at_power 1 r)

end
end Voronoi.Extremes
