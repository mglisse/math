import Voronoi.LocalRings.Caps

/-!
# A simultaneous annulus witness for both endpoints
-/

namespace Voronoi.LocalRings

open Finset Timeline Endpoint Rounding Log Exponent.Spatial Orders.Space LocalGrid Exponent.Count
open scoped Classical
noncomputable section

variable {α ι : Type} [LinearOrder ι]
variable {A B : α × α → Finset ι} {φ : α → ι → ι} {P : α → Finset ι}
variable {E : Type} [MetricSpace E] {S : Finset E} {p : α → ι → E}
variable {k n C D t s r L : ℕ} {K : ℝ} {x y : α} {i j l : ι}
variable {g : Grid p} {a : Bool} {e : α × α}
variable {d h b m R : ℕ} {u v w y' : Fork g A} {F G : Plot (Fork g A)}
variable {S' T : Finset (Fork g A)} {z z' : Tag α ι × Tag α ι} {c : Tag α ι}
variable {H : Finset (Tag α ι × Tag α ι)}
variable {f : Fork g A → Tag α ι × Tag α ι}
variable {U : Finset (α × α)} {q₀ j₀ : ℕ}

variable [Nonempty ι] [Fintype α] [Fintype ι]

variable {Z β : Type} [Fintype Z] {V : Bool → Z → β} {e : Z → Name α ι}
variable {G₀ : ℝ} {Y : Z → ℕ → ℕ} {u v : Z}

open Grid (required enough)

theorem bound (D : ℕ) (j : Fin b) : (j.val+1)*enough D < required D b :=
  Nat.lt_succ_of_le (Nat.mul_le_mul_right _ j.isLt)

theorem start (D : ℕ) (j : Fin b) : j.val*enough D < required D b :=
  (Nat.mul_le_mul_right (enough D) j.isLt.le).trans_lt (Nat.lt_succ_self _)

omit [Fintype α] in
theorem hit (k : 1 ≤ K) (cmp : Comparable p A K) (o : 1 ≤ G₀)
    (pack : Packing E (8*(K*G₀)+2) D)
    (ord : Earlier V Y (required D b)) (full : ∀ z i, i < required D b → g.mark A (e z) (Y z i))
    (z : Z) (j : Fin b) : ∃ i ∈ A (labels (e z)),
      ∀ a, lengthAt p (e z) i a ∈ Set.Icc (G₀*(4*g.rad (cap V Y z (j.val*enough D))))
        (4*g.rad (Y z ((j.val+1)*enough D))) := by
  let r := j.val*enough D
  let t := (j.val+1)*enough D
  have eq : t = r+enough D := Nat.succ_mul _ _
  have sr : r ≤ t := by omega
  have sm : t < required D b := bound D j
  let U := Ioc r t
  obtain ⟨_,i,h,_,_,y,_⟩ := full z 0 (Nat.succ_pos _)
  have c := across ord (a:=false) (u:=z) (v:=z) rfl (Nat.zero_le r) (sr.trans_lt sm)
  refine g.witness k cmp o pack h (g.tracks y c) (M := U.image (Y z)) ?_ ?_
  · have inj : Set.InjOn (Y z) (↑U : Set ℕ) := by
      apply StrictMonoOn.injOn
      exact fun _ _ _ l d => ord false z z rfl _ _ d ((mem_Ioc.mp l).2.trans_lt sm)
    rw [card_image_of_injOn inj,show U = Ioc r t from rfl,Nat.card_Ioc,eq,Nat.add_sub_cancel_left]
    exact Nat.lt_succ_self _
  intro w hw
  obtain ⟨l,d,rfl⟩ := mem_image.mp hw
  obtain ⟨s,a1⟩ := mem_Ioc.mp d
  have sl := a1.trans_lt sm
  exact ⟨gap ord z s sl,grow ord z a1 sm,full _ _ sl⟩

end
end Voronoi.LocalRings
