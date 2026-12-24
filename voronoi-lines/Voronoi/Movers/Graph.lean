import Voronoi.Movers.Signs
import Voronoi.Orders.Density

/-!
# Moving pairs on a graph of skew lines

With an arbitrary fixed number of logarithms, even a weighted
bound holds. The number of steps needed can depend on that depth.
-/

namespace Voronoi.Movers

open LinearSlice Exponent Nearest LiftedSlice Log.Wall Reach Finset Exponent.Count Short
open scoped Classical
noncomputable section

variable {α β : Type} {b n m k q l h J : ℕ}
variable {X Y P Q U W D : R3} {p a z H r t : ℝ} {M : Site R3}
variable {A : α → Site R3} {V : Finset α} {s : α → Bool} {i j c d : α}
variable {f : View}
variable {F T : α → α → Prop} {left : α → Prop} {L R B : Fin b → ℝ}


open Agreement Budget

theorem height_bound (n m d J b : ℕ) :
    Bound (J+1) (fun u => Orders.density (price n m d (J+1) b (levels u))) := by
  have t := (Bound.const (Fintype.card (Bool × Bool)^b)).mul (bill_bound n m d J)
  have p : Bound 1 levels := (Bound.var.pow 4).log
  have z := t.comp p
  rw [Nat.add_comm] at z
  exact (Bound.const _).mul (z.mul (Bound.const _))

/-- Every edge can be paid at an endpoint, with a bound on the
weighted sum for arbitrary natural weights on the vertices. -/
theorem weighted (J : ℕ) :
    ∃ b C : ℕ, ∀ {α : Type} [Fintype α] [LinearOrder α]
      {A : α → Site R3} {left : α → Prop} {E : Finset (α × α)} {L R : Fin b → ℝ},
      Skew A → (∀ e ∈ E, left e.1 ∧ ¬left e.2) →
      (∀ t, 0 ≤ L t) → (∀ t, L t ≤ R t) → (∀ ⦃t u⦄, t < u → 100*R t < L u) →
      (∀ e ∈ E, ∀ t, meets A e.1 e.2 (L t) (R t)) →
      Timeline.Cheap E (C * (steps J (Fintype.card α) + 1)) := by
  obtain ⟨d,g,ax⟩ := axes
  obtain ⟨n,p⟩ := finite_paths
  obtain ⟨m,c⟩ := Log.Gate.codes
  let b := required n m (J+1)
  obtain ⟨C,y⟩ := Recursive.linear_bound (height_bound n m d J b)
  refine ⟨b,C,?_⟩
  intro α _ _ A left E L R sk lr pos cap gaps w
  have s := levels_large (Fintype.card α)
  have z := moving (F:=fun i j => (i,j) ∈ E) (q:=levels (Fintype.card α)) (left:=left)
    (J:=J+1) ax p c sk s.le (le_refl b) (fun _ _ h => lr _ h) pos cap gaps
    (fun _ _ h => w _ h)
  have many : (univ : Finset α).card ≤ 2^levels (Fintype.card α) := by
    rw [card_univ]
    exact (Nat.le_self_pow (by decide : 4 ≠ 0) _).trans s.le
  intro f
  exact (Orders.cheap z many (E:=E) (fun _ m => m) f).trans (Nat.mul_le_mul_right _ (y _))

/-- Moving pairs lemma, Section 1 of ITERATES.md. -/
theorem graph (J : ℕ) :
    ∃ b C : ℕ, ∀ {α : Type} [Fintype α] [LinearOrder α]
      {A : α → Site R3} {left : α → Prop} {E : Finset (α × α)} {L R : Fin b → ℝ},
      Skew A → (∀ e ∈ E, left e.1 ∧ ¬left e.2) →
      (∀ t, 0 ≤ L t) → (∀ t, L t ≤ R t) → (∀ ⦃t u⦄, t < u → 100*R t < L u) →
      (∀ e ∈ E, ∀ t, meets A e.1 e.2 (L t) (R t)) →
      E.card ≤ C * (steps J (Fintype.card α) + 1) * Fintype.card α := by
  obtain ⟨b,C,g⟩ := weighted J
  refine ⟨b,C,?_⟩
  intro α _ _ A left E L R sk lr pos cap gaps w
  simpa using g sk lr pos cap gaps w (fun _ => 1)

end
end Voronoi.Movers
