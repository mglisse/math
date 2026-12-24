import Voronoi.Origins.Distance

/-!
# Passing from distance ranges to the two hypotheses for counting directions
-/

namespace Voronoi.Origins

open Revisits Fine Depot Finset Timeline Tickets Branches Lanes
open scoped Classical
noncomputable section

variable {α β γ δ ι κ τ ν : Type}
variable {I J : Finset ι} {i j u v : ι}
variable {p q r s : ι → γ} {e : ι → α × α} {k : ι → κ}
variable {f : ι → β} {w w' : γ → τ} {a : Trio ι α}
variable {b n D K L h m F N : ℕ}
variable {R : ι → ι → Prop} {G : ι → Prop} {d t : ι → γ}
variable {g : ι → ν} {u : ι → δ}
open Repetition Heavy
variable [PartialOrder γ]
open Exponent.Nearest
variable {X : Type} [PseudoMetricSpace X]
variable {x : ι → X} {o : X} {S : ℝ} {Y W A B T : ι → ℝ}
variable {c : γ → X} {len : γ → ℝ}

/-- The travel theorem is allowed to be used on any subset. -/
def Travel (I : Finset ι) (a : Trio ι α) (Y T : ι → ℝ) (N : ℕ) :=
  ∀ J ⊆ I, ∀ S : ℝ, (∀ i ∈ J, Y i ≤ S ∧ S ≤ T i) → J.card ≤ a.width J * N

/-- At the origin, use either a small pointwise error or one
common scale which exceeds the travel length. -/
def Room (I : Finset ι) (x : ι → X) (A B T : ι → ℝ) :=
  ∃ o : X, (∀ i ∈ I, dist (x i) o ≤ A i) ∨
    ∃ S : ℝ, ∀ i ∈ I, dist (x i) o ≤ 2*S ∧ T i < S ∧ S ≤ B i

theorem Room.sub (u : Room I x A B T) (j : J ⊆ I) : Room J x A B T := by
  obtain ⟨O,l|⟨t,l⟩⟩ := u
  · exact ⟨O,.inl fun _ y => l _ (j y)⟩
  exact ⟨O,.inr ⟨t,fun _ y => l _ (j y)⟩⟩

/-- A common upper bound for the radii of the group is only
needed when there is a scale S. -/
def Angular (I : Finset ι) (a : Trio ι α) (k : ι → κ) (p : ι → γ)
    (x : ι → X) (A B T : ι → ℝ) (m : ℕ) :=
  ∀ J ⊆ I, Room J x A B T → J.card ≤ price J a k p * m

omit [PartialOrder γ] in
theorem Angular.sub (u : Angular I a k p x A B T m) (j : J ⊆ I) :
    Angular J a k p x A B T m :=
  fun _ l => u _ (l.trans j)

omit [PartialOrder γ] in
theorem range (w : Travel I a Y T N) (u : Angular I a k p x A B T m)
    (z : ∀ i ∈ I, dist (x i) o ≤ 2*S ∧ Y i ≤ S ∧ S ≤ B i) :
    I.card ≤ price I a k p * (N+m) := by
  rw [mul_add]
  apply Fine.split (fun i => S ≤ T i)
  · intro J j h
    exact (w J j S (fun _ l => ⟨(z _ (j l)).2.1,h _ l⟩)).trans
      (Nat.mul_le_mul_right _ ((width_le J a k p).trans (price_sub j ..)))
  intro J j h
  exact (u _ j ⟨o,.inr ⟨S,fun _ l =>
    ⟨(z _ (j l)).1,lt_of_not_ge (h _ l),(z _ (j l)).2.2⟩⟩⟩).trans
      (Nat.mul_le_mul_right _ (price_sub j ..))

/-- The inequalities come from the scale of the coarse node,
the common scale at its given ancestors and the nesting of the tree. -/
structure Layout (I : Finset ι) (p t : ι → γ) (len : γ → ℝ) (c : γ → X)
    (x : ι → X) (Y A B : ι → ℝ) : Prop where
  antitone : Antitone len
  nested : ∀ ⦃v w⦄, v ≤ w → dist (c v) (c w) ≤ 2*len v
  placed : ∀ i ∈ I, ∀ v, v ≤ p i → dist (x i) (c v) ≤ 2*len v
  pos : ∀ i ∈ I, 0 < Y i
  coarse : ∀ i ∈ I, Y i ≤ len (p i)
  pin : ∀ i ∈ I, 100*len (p i) ≤ A i
  room : ∀ ⦃i⦄, i ∈ I → ∀ ⦃j⦄, j ∈ I → p i = p j → 4*len (t j) ≤ B i

theorem Layout.sub (u : Layout I p t len c x Y A B) (j : J ⊆ I) :
    Layout J p t len c x Y A B :=
  ⟨u.antitone,u.nested,fun _ l => u.placed _ (j l),fun _ l => u.pos _ (j l),
    fun _ l => u.coarse _ (j l),fun _ l => u.pin _ (j l),fun _ l _ n => u.room (j l) (j n)⟩

end
end Voronoi.Origins
