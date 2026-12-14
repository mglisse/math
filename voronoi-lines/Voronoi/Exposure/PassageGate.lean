import Voronoi.Exposure.Passage

/-!
# Preserving all the strict initial inequalities for crossing a plane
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

open Log

structure Space (G : Gate R3) (σ τ : Bool) (l u : ℝ) (i j : Site R3) (X : R3) : Prop where
  first : Within σ l u i X
  second : Within τ l u j X
  cuts : G.Cuts (i.foot X) (j.foot X)
  base : 2*inner ℝ X G.O-2*i.score X < G.low
  high : G.low < l
  avoids : inner ℝ (G.crossing (i.foot X) (j.foot X)-G.O) G.f.N < 0

def Ready (S : Sample R3 (some d)) (G : Gate R3) (s : S.label → Bool)
    (i j : S.label) (W : Finset S.label) (l u : ℝ) :=
  S.Hit W i j ∧ Space G (s i) (s j) l u (S.L i) (S.L j) (S.X W)

theorem Space.near {σ τ : Bool} (a : Space G σ τ l u (S.L i) (S.L j) (S.X W)) :
    ∀ᶠ z : (S.label → Site R3) × R3 in 𝓝 (S.L,S.X W),
      Space G σ τ l u (z.1 i) (z.1 j) z.2 := by
  let β := (S.label → Site R3) × R3
  let x : β := (S.L,S.X W)
  let P (k : S.label) (z : β) := (z.1 k).foot z.2
  have p (k) : Continuous (P k) := by
    unfold β P Site.foot Site.atStation Site.station
    fun_prop
  have d (k) : ContinuousAt (fun z => G.dist (P k z)) x :=
    ((p k).continuousAt.sub continuousAt_const).inner continuousAt_const
  have b : Continuous (fun z : β => 2*inner ℝ z.2 G.O-2*(z.1 i).score z.2) := by
    unfold β Site.score Site.station
    fun_prop
  have w : ContinuousAt (fun z => G.weight (P i z) (P j z)) x :=
    (d i).div ((d i).sub (d j)) a.cuts.margin.ne'
  have c : ContinuousAt (fun z => G.crossing (P i z) (P j z)) x :=
    ((continuousAt_const.sub w).smul (p i).continuousAt).add (w.smul (p j).continuousAt)
  have f : ContinuousAt (fun z => inner ℝ (G.crossing (P i z) (P j z)-G.O) G.f.N) x :=
    (c.sub (continuousAt_const (y:=G.O))).inner (continuousAt_const (y:=G.f.N))
  filter_upwards [a.first.near (S:=S) (i:=i) (W:=W),a.second.near (S:=S) (i:=j) (W:=W),
    (d i).eventually_const_lt a.cuts.pos,(d j).eventually_lt_const a.cuts.neg,
    (b.continuousAt (x:=x)).eventually_lt_const a.base,f.eventually_lt_const a.avoids]
      with z p q h k t e
  exact ⟨p,q,⟨h,k⟩,t,a.high,e⟩

theorem Space.step {B : S.label → Site R3} (a : Space G (s i) (s j) l u (B i) (B j) X)
    (q : Pair B i j T X) (sub : V ⊆ T) (mi : i ∈ V) (mj : j ∈ V) (ne : i ≠ j) :
    Step G B V s i j X l u := by
  have l' := Ioo_subset_Icc_self a.first.2.2
  have r' := Ioo_subset_Icc_self a.second.2.2
  exact ⟨⟨win q sub mi mj ne a.first a.second,a.cuts,a.base.le,
    a.high.trans_le (a.cuts.level_bounds l' r').1,a.avoids.le⟩,l',r'⟩

def safe (S : Sample R3 (some d)) (G : Gate R3) (s : S.label → Bool) (L H : Fin b → ℝ) :
    Safety S := fun W i j B X =>
  ∀ t, Ready S G s i j W (L t) (H t) → Space G (s i) (s j) (L t) (H t) (B i) (B j) X

theorem perturb (S : Sample R3 (some d)) (G : Gate R3) (s : S.label → Bool) (L H : Fin b → ℝ) :
    ∃ Y : Layout S, Good Y (safe S G s L H) := by
  have k : ∀ W i j, S.Hit W i j → ∀ᶠ z : (S.label → Site R3) × R3 in 𝓝 (S.L,S.X W),
      safe S G s L H W i j z.1 z.2 := by
    intro W i j _
    simp only [safe,eventually_all]
    exact fun _ a => Space.near a.2
  obtain ⟨Y,_,g⟩ := realize_joined (P:=fun _ => True) (Eventually.of_forall fun _ => trivial) k
  exact ⟨Y,g⟩

end Flow

end
end Voronoi.Exposure
