import Voronoi.Departure.Straddle

/-!
# Keeping each observation in its interval under a small perturbation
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

open Filter
open scoped Topology

def projected (S : ι → Site R3) (Z : ι → R3) (i : ι) := (S i).foot (Z i)

theorem project_le (L : Site R3) (X Z : R3) : dist (L.foot X) (L.foot Z) ≤ dist (L.foot X) Z := by
  have e := travel_le L Z (L.foot X)
  rw [travel_norm,Arbitrary.foot_self,← dist_eq_norm,← dist_eq_norm] at e
  exact e

/-- Move the reference Q by exactly the displacement of the query.
This leaves the angular coordinate unchanged even at an interval endpoint. -/
theorem Across.perturb (v : Across V L Z N i j (ε/2) x y)
    (distinct : Arbitrary.Distinct L) (ne : i ≠ j) (pe : 0 < ε) :
    ∀ᶠ S in 𝓝 L, Across V S (projected S Z) N i j ε x y := by
  obtain ⟨X,Q,u,a⟩ := v
  let W := ε*‖h N (X-Q)‖
  let q := fun Y : R3 => Y-(X-Q)
  have old : q X = Q := by unfold q; abel
  have pos : 0 < W := mul_pos pe ((div_pos_iff_of_pos_right u.height).mp u.pos)
  let near (S : ι → Site R3) (Y : R3) (k : ι) :=
    dist ((S k).foot Y) (q Y) < W ∧ dist ((S k).foot Y) (Z k) < W
  let win (S : ι → Site R3) (Y : R3) :=
    ∀ k ∈ V, k ≠ i → k ≠ j → (S k).score Y < (S i).score Y
  have contacts (k : ι) (m : k = i ∨ k = j) :
      ∀ᶠ z : (ι → Site R3) × R3 in 𝓝 (L,X), near z.1 z.2 k := by
    have e : Continuous (fun z : (ι → Site R3) × R3 => (z.1 k).foot z.2) := by
      unfold Site.foot Site.atStation Site.station
      fun_prop
    have g : Continuous (fun z : (ι → Site R3) × R3 => q z.2) := by unfold q; fun_prop
    have p : dist ((L k).foot X) (q X) < W ∧ dist ((L k).foot X) (Z k) < W := by
      rw [old]
      unfold W at pos ⊢
      constructor <;> linarith only [pos,u.small k m,u.anchor k m]
    exact (((e.dist g).continuousAt (x:=(L,X))).eventually_lt_const p.1).and
      (((e.dist (continuous_const (y:=Z k))).continuousAt (x:=(L,X))).eventually_lt_const p.2)
  have strict : ∀ᶠ z : (ι → Site R3) × R3 in 𝓝 (L,X), win z.1 z.2 := by
    have f (i) : Continuous (fun z : (ι → Site R3) × R3 => (z.1 i).score z.2) := by
      unfold Site.score Site.station
      fun_prop
    unfold win
    refine V.eventually_all.mpr fun k m => ?_
    by_cases w : k ≠ i ∧ k ≠ j
    · exact (((f k).continuousAt (x:=(L,X))).eventually_lt (f i).continuousAt
        (u.strict _ m w.1 w.2)).mono fun _ e _ _ => e
    · exact Eventually.of_forall fun _ p q => (w ⟨p,q⟩).elim
  have keep := ((contacts i (.inl rfl)).and (contacts j (.inr rfl))).and strict
  have r := straddle distinct ne.symm u.tie
    (P:=fun S Y => (near S Y i ∧ near S Y j) ∧ win S Y) keep
  filter_upwards [r] with S p
  obtain ⟨Y,⟨⟨l,b⟩,win⟩,tie⟩ := p
  have e : Y-q Y = X-Q := by unfold q; abel
  have close (k) (m : k = i ∨ k = j) : near S Y k := m.elim (fun h => h.symm ▸ l) (fun h => h.symm ▸ b)
  refine ⟨Y,q Y,⟨?_,?_,?_,?_,?_,tie,win⟩,?_⟩
  · rw [e]; exact u.height
  · rw [e]; exact u.pos
  · rw [e]; linarith only [pe,u.cap]
  · intro k m
    rw [e]
    exact (close k m).1.le
  · intro k m
    rw [e]
    exact (project_le _ _ _).trans (close k m).2.le
  · rw [e]; exact a

end
end Voronoi.Departure
