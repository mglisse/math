import Voronoi.Departure.Framed

/-!
# A common pole with arbitrary azimuths
-/

namespace Voronoi.Departure

open Finset Exponent Axial Reach
open scoped Classical
noncomputable section

variable {ι : Type} {a b c d i j l : ι} {V : Finset ι} {E : Finset (ι × ι)}
variable {f : Frame R3} {L : ι → Site R3} {Z : ι → R3} {G F : ι → ι → Prop}
variable {n m q k p : ℕ} {l₀ z₀ : Fin n → ℝ} {e : Fin m ↪o Fin n}
variable {s t x r w A H K ε δ : ℝ} {X Y O Q N : R3}

open Nearest Height Book
variable {B : Book ι n} {u : Fin n} {U : ι → ι → ℝ}
variable {x₀ y₀ D θ β y : ℝ} {S : ι → Site R3}
variable {C : Gauge}

/-- The extra observation supplies the vertical tilt bound. -/
structure Net (C : Gauge) where
  m : ℕ
  code : R3 → Fin m
  axes : ∀ N : R3, ‖N‖ = 1 → ∃ g : Fin m → Frame R3, ∀ T : R3, ‖T‖ = 1 → inner ℝ N T = 0 →
    (g (code T)).N = N ∧ ‖T-(g (code T)).T‖ < C.ε
  length : ℕ
  big : frameSize ≤ length

theorem net (C : Gauge) : Nonempty (Net C) := by
  obtain ⟨m,c,h⟩ := Polar.frames Frame.euclidean C.pos
  exact ⟨m,c,h,frameSize,le_rfl⟩

namespace Net

def steps (A : Net C) := A.m * A.length + 1
def cost (A : Net C) (m : ℕ) := A.m ^ A.steps * frameCost m

theorem routed [LinearOrder ι] (A : Net C) {l₀ z₀ : Fin A.steps → ℝ}
    (unit : ‖N‖ = 1) (pos : ∀ k, 0 < l₀ k) (valid : ∀ k, l₀ k ≤ z₀ k)
    (gap : ∀ ⦃k j⦄, k < j → C.K*z₀ k ≤ l₀ j)
    (R : Route V Z) {M : R.Label → Site R3}
    (D : Directions (V.image R.label) M) (same : ∀ i, L i = M (R.label i))
    (ok : ∀ e ∈ E, R.join e.1 e.2)
    (base : ∀ i ∈ V, (L i).foot (Z i) = Z i) (size : V.card ≤ m)
    (ends : E ⊆ V ×ˢ V) (diff : ∀ e ∈ E, Z e.1 ≠ Z e.2)
    (obs : ∀ e ∈ E, ∀ k, Across (R.others e.1 e.2) L Z N e.1 e.2 C.ε (l₀ k) (z₀ k)) :
    E.card ≤ A.cost m * V.card := by
  by_cases ne : E.Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.mp ne,card_empty]
    exact Nat.zero_le _
  obtain ⟨g,good⟩ := A.axes N unit
  let z k := min (z₀ k) C.ε
  have I : Bands C l₀ z := by
    refine ⟨pos,?_,fun _ => min_le_right _ _,?_⟩
    · obtain ⟨e,he⟩ := ne
      intro k
      obtain ⟨_,_,u,h⟩ := obs e he k
      exact le_min (valid k) (h.1.trans u.cap)
    · intro k j lt
      exact (mul_le_mul_of_nonneg_left (min_le_left _ _)
        (by linarith only [C.large])).trans (gap lt)
  let W (w : Fin A.steps → Fin A.m) :=
    E.filter (fun e => ∀ k, Encoded (R.others e.1 e.2) L Z (g (w k)) e.1 e.2 C.ε (l₀ k) (z k))
  have cov : E ⊆ univ.biUnion W := by
    intro e h
    choose X Q U using obs e h
    let T := fun k => Polar.ray N (X k-Q k)
    refine mem_biUnion.mpr ⟨A.code ∘ T,mem_univ _,mem_filter.mpr ⟨h,?_⟩⟩
    intro k
    obtain ⟨a,b⟩ := good (T k) (U k).1.spot.read.unit (Polar.perpendicular unit _)
    refine ⟨X k,Q k,?_⟩
    rw [Function.comp_apply,a]
    exact ⟨(U k).1,⟨(U k).2.1,le_min (U k).2.2 (U k).1.cap⟩,b⟩
  have bound (w) : (W w).card ≤ frameCost m * V.card := by
    have many : Fintype.card (Fin A.m) * A.length < A.steps := by
      rw [Fintype.card_fin,steps]
      exact Nat.lt_succ_self _
    obtain ⟨c,t,col⟩ := Exponent.Count.repeated w many
    have sub : W w ⊆ E := filter_subset _ _
    apply framed (f:=g c) I R D same (fun _ m => ok _ (sub m)) base size (sub.trans ends) (fun _ m => diff _ (sub m)) t A.big
    intro e h k
    rw [← col k]
    exact (mem_filter.mp h).2 (t k)
  apply (card_le_card cov).trans
  refine (Storage.union_card_le univ W (fun w _ => bound w)).trans ?_
  simp only [card_univ,Fintype.card_fun,Fintype.card_fin,cost,mul_assoc,le_refl]

/-- With one point per line, all distinct vertices can be joined. -/
theorem count [LinearOrder ι] (A : Net C) {l₀ z₀ : Fin A.steps → ℝ}
    (unit : ‖N‖ = 1) (pos : ∀ k, 0 < l₀ k) (valid : ∀ k, l₀ k ≤ z₀ k)
    (gap : ∀ ⦃k j⦄, k < j → C.K*z₀ k ≤ l₀ j)
    (D : Directions V L) (base : ∀ i ∈ V, (L i).foot (Z i) = Z i) (size : V.card ≤ m)
    (ends : E ⊆ V ×ˢ V) (diff : ∀ e ∈ E, Z e.1 ≠ Z e.2)
    (obs : ∀ e ∈ E, ∀ k, Across V L Z N e.1 e.2 C.ε (l₀ k) (z₀ k)) :
    E.card ≤ A.cost m * V.card := by
  refine A.routed (L:=L) (M:=L) unit pos valid gap (Route.single V Z) ?_ (fun _ => rfl)
    (fun e he d => diff _ he (congrArg Z d)) base size ends diff ?_
  · simpa only [Route.single,Finset.image_id] using D
  intro e he k
  obtain ⟨X,Q,t,w⟩ := obs e he k
  exact ⟨X,Q,⟨t.height,t.pos,t.cap,t.small,t.anchor,t.tie,
    fun _ m => t.strict _ (mem_filter.mp m).1⟩,w⟩

end Net

end
end Voronoi.Departure
