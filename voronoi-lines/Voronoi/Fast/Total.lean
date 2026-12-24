import Voronoi.Fast.Counts

/-!
# An iterated logarithm for boundedly many layers of edge colors
-/

namespace Voronoi.Fast

open Compression Finset Log Log.Cut Log.Cut.Overlap
open scoped Classical
noncomputable section

variable {α β ι : Type} {k r n b t h H M i j l d m : ℕ}
variable {V : Bool → α → β} {E F S T : Finset α}
variable {P : α → α → Prop} {a : Bool} {e f g x y z : α}
variable {c : α → ℕ} {Y : Track α} {Z : Bool → ℕ → α → α}
variable {C : ι → α → α → Prop} {U W : Finset ι}
variable {L R : Bool → α → α} {D : ι → α → ℕ}
variable {N B A : ℕ}

open Agreement

theorem price_bound {f : ℕ → ℕ} (a : Bound r f) (b n : ℕ) :
    Bound r (fun M => price b (f M) n) := by
  induction n with
  | zero => exact a
  | succ n ih => exact expand_bound (expand_bound ih _) _

theorem cost_bound (b r : ℕ) : Bound r (cost b r) :=
  price_bound (total_bound b r) _ _

theorem at_power (b r : ℕ) : Bound r (fun h => cost b (r+1) (2^h)) :=
  price_bound (Compression.at_power b r) _ _

theorem iterated (r k : ℕ) :
    ∃ h N b L : ℕ, ∀ {α β : Type} {V : Bool → α → β} {E : Finset α}
      {D : Fin b → α → ℕ} {M : ℕ},
      Safe V E univ D N k h M →
      E.card ≤ L*(steps r M+1)*((E.image (V false)).card + (E.image (V true)).card) := by
  let b := layers k (r+1) + 1
  obtain ⟨L,l⟩ := Recursive.linear_bound (cost_bound (Fintype.card (Fin b)) (r+1))
  refine ⟨length (r+1),size (r+1),b,L,?_⟩
  intro α β V E D M y
  have x : layers k (r+1) < (univ : Finset (Fin b)).card := by
    rw [card_univ,Fintype.card_fin]; exact Nat.lt_succ_self _
  exact Thin.mono (count y x) (l M)

theorem Proper.sub (p : Proper V E c h M) (l : S ⊆ E) : Proper V S c h M :=
  ⟨fun _ m => p.cap (l m),fun _ _ _ a b => p.adjacent (l a) (l b),
    fun _ _ _ _ _ d x y => p.arms d (x.mono l) (y.mono l)⟩

/-- A single proper edge coloring avoiding fast walks up to a fixed order. -/
theorem single (r : ℕ) :
    ∃ h L : ℕ, ∀ {α β : Type} {V : Bool → α → β} {E : Finset α}
      {c : α → ℕ} {M : ℕ},
      Proper V E c h M →
      E.card ≤ L*(steps r M+1)*((E.image (V false)).card + (E.image (V true)).card) := by
  obtain ⟨h,N,b,L,g⟩ := iterated r 0
  refine ⟨h,L,?_⟩
  intro α β V E c M x
  apply g (D:=fun _ => c)
  intro S s _ W _ n
  obtain ⟨i,m⟩ := card_pos.mp n
  exact ⟨i,m,x.sub s⟩

end
end Voronoi.Fast
