import Voronoi.Exposure.Loss
import Voronoi.LinearSlice.Motion

/-!
# Bounds on the two signed feet in an open band
-/

namespace Voronoi.Exposure

open Finset Set Filter Exponent Exponent.Nearest Exponent.LiftedSlice Exponent.Count
open scoped Classical Topology
noncomputable section

namespace Flow

variable {α : Type} {d q b n m k h : ℕ} {S : Sample R3 (some d)}
variable {W V T : Finset S.label} {i j a c : S.label} {Y : Layout S} {X U : R3}
variable {s : S.label → Bool} {F : S.label → S.label → Prop} {r r' : Fin (S.k+2)}
variable {G : Log.Gate R3} {M : Log.Wall R3} {l u p z : ℝ} {L H : Fin b → ℝ}

def Within (σ : Bool) (l u : ℝ) (i : Site R3) (X : R3) :=
  side σ (i.station X) ∧ i.station X ≠ 0 ∧ ‖i.foot X‖^2 ∈ Ioo l u

structure Pass (S : Sample R3 (some d)) (s : S.label → Bool) (i j : S.label)
    (W : Finset S.label) (l u : ℝ) : Prop where
  hit : S.Hit W i j
  first : Within (s i) l u (S.L i) (S.X W)
  second : Within (s j) l u (S.L j) (S.X W)

theorem Pass.flip (w : Pass S s i j W l u) : Pass S s j i W l u :=
  ⟨⟨w.hit.mem,w.hit.right,w.hit.left,w.hit.ne.symm⟩,w.second,w.first⟩

theorem Within.near {σ : Bool} (a : Within σ l u (S.L i) (S.X W)) :
    ∀ᶠ z : (S.label → Site R3) × R3 in 𝓝 (S.L,S.X W), Within σ l u (z.1 i) z.2 := by
  have v : Continuous (fun z : (S.label → Site R3) × R3 => (z.1 i).station z.2) := by
    unfold Site.station
    fun_prop
  have p : Continuous (fun z : (S.label → Site R3) × R3 => ‖(z.1 i).foot z.2‖^2) := by
    unfold Site.foot Site.atStation Site.station
    fun_prop
  have c := v.continuousAt (x:=(S.L,S.X W))
  have g : ∀ᶠ z : (S.label → Site R3) × R3 in 𝓝 (S.L,S.X W),
      side σ ((z.1 i).station z.2) ∧ (z.1 i).station z.2 ≠ 0 := by
    have e := a.1
    unfold side at *
    split at e
    · next h =>
        filter_upwards [c.eventually_const_lt (lt_of_le_of_ne e a.2.1.symm)] with _ b
        exact ⟨by rw [if_pos h]; exact b.le,b.ne'⟩
    · next h =>
        filter_upwards [c.eventually_lt_const (lt_of_le_of_ne e a.2.1)] with _ b
        exact ⟨by rw [if_neg h]; exact b.le,b.ne⟩
  have h := p.continuousAt (x:=(S.L,S.X W))
  filter_upwards [g,h.eventually_const_lt a.2.2.1,h.eventually_lt_const a.2.2.2] with z q l r
  exact ⟨q.1,q.2,l,r⟩

theorem win {B : S.label → Site R3} (p : Pair B i j T X)
    (sub : V ⊆ T) (left : i ∈ V) (right : j ∈ V) (ne : i ≠ j)
    (a : Within (s i) l u (B i) X) (b : Within (s j) l u (B j) X) :
    Win B V s i j X :=
  ⟨left,right,ne,p.tie,fun k h => p.strict k (sub h),a.1,b.1⟩

def row (S : Sample R3 (some d)) (i : S.label) (L H : Fin b → ℝ) (t : Fin b)
    (W : Finset S.label) := ‖S.Q W i‖^2 ∈ Ioo (L t) (H t)

def Works (S : Sample R3 (some d)) (V : Finset S.label) (L H : Fin b → ℝ) (t : Fin b) :=
  ∀ i ∈ V, Clear S V (row S i L H t)

def failures (d n : ℕ) := n*loss d n

theorem good_steps (size : V.card ≤ n) (ord : ∀ ⦃t u⦄, t < u → H t < L u) :
    Reach.Usually (failures d n) (Works S V L H) := by
  refine Reach.Usually.all (P:=fun i t => Clear S V (row S i L H t)) size ?_
  intro i _
  refine clear ?_ size
  intro t u W h g
  rcases lt_trichotomy t u with a|a|a
  · exact ((h.2.trans (ord a)).not_ge g.1.le).elim
  · exact a
  · exact ((g.2.trans (ord a)).not_ge h.1.le).elim

end Flow

end
end Voronoi.Exposure
