import Voronoi.Exposure.Graph
import Voronoi.Exposure.Rows

/-!
# Room for perturbing queries and sites in fixed coordinates
-/

namespace Voronoi.Exposure

open Finset Exponent Exponent.Nearest Set Filter
open scoped Classical Topology
noncomputable section

variable {α : Type} {L B : α → Site R3} {S T U V : Finset α}
variable {i j k l : α} {x y z p v w e : R3} {t r s : ℝ} {a b d m n G : ℕ}

open Count

variable {S : Sample R3 (some d)} {W T U V : Finset S.label} {i j k l : S.label}
variable {Y : Layout S} {h : S.Hit W i j}
variable {q : ℕ} {safe : Safety S} {G : TestGraph S q} {e : G.edge}

open Local
variable {κ ε δ : ℝ} {O T P U X : R3} {A : Annuli n κ} {s : Scale R3}

/-- Open tolerances in the physical chart. Choose them after the
chart and the finite list of annuli have been fixed. -/
structure Room (Y : Layout S) (s : Scale R3) (O : R3) (δ : ℝ) (A : Annuli n κ) : Prop where
  direction : ∀ i, ‖s.v (Y.1 i)-s.v (S.L i)‖ ≤ 1
  gradient : ∀ i, ‖s.Q (Y.1 i) O-s.Q (S.L i) O‖ ≤ δ
  residual : ∀ i, ‖s.A (Y.1 i) O-s.A (S.L i) O‖ ≤ δ
  query : ∀ W i j V k, ‖s.chart (Y.2 (W,i,j,V))-S.Y s W‖ ≤ δ*A.lo k

theorem near_at {β : Type} [TopologicalSpace β] {F : β → R3} {b : β}
    (h : ContinuousAt F b) (p : 0 < δ) :
    ∀ᶠ u in 𝓝 b, ‖F u-F b‖ ≤ δ := by
  have v := ((h.sub (continuousAt_const (y:=F b))).norm).eventually_lt_const
    (by simpa using p : ‖F b-F b‖ < δ)
  exact v.mono fun _ a => a.le

theorem room (S : Sample R3 (some d)) (s : Scale R3) (O : R3) (p : 0 < δ) (A : Annuli n κ) :
    ∀ᶠ Y in 𝓝 (start S), Room Y s O δ A := by
  have v : ∀ᶠ Y in 𝓝 (start S), ∀ i, ‖s.v (Y.1 i)-s.v (S.L i)‖ ≤ 1 := by
    refine eventually_all.mpr fun i => near_at (b:=start S) (F:=fun Y : Layout S => s.v (Y.1 i))
      ?_ zero_lt_one
    unfold Scale.v
    fun_prop
  have g : ∀ᶠ Y in 𝓝 (start S), ∀ i, ‖s.Q (Y.1 i) O-s.Q (S.L i) O‖ ≤ δ := by
    refine eventually_all.mpr fun i => near_at (b:=start S) (F:=fun Y : Layout S => s.Q (Y.1 i) O) ?_ p
    unfold Scale.Q Site.foot Site.atStation Site.station
    fun_prop
  have r : ∀ᶠ Y in 𝓝 (start S), ∀ i, ‖s.A (Y.1 i) O-s.A (S.L i) O‖ ≤ δ := by
    refine eventually_all.mpr fun i => near_at (b:=start S) (F:=fun Y : Layout S => s.A (Y.1 i) O) ?_ p
    unfold Scale.A Site.residual Site.foot Site.atStation Site.station
    fun_prop
  have m : ∀ᶠ Y in 𝓝 (start S), ∀ W i j V k,
      ‖s.chart (Y.2 (W,i,j,V))-S.Y s W‖ ≤ δ*A.lo k := by
    refine eventually_all.mpr fun W => eventually_all.mpr fun i =>
      eventually_all.mpr fun j => eventually_all.mpr fun V => eventually_all.mpr fun k => ?_
    exact near_at (b:=start S) (F:=fun Y : Layout S => s.chart (Y.2 (W,i,j,V)))
      (by fun_prop) (mul_pos p (A.lo_pos k))
  filter_upwards [v,g,r,m] with _ a b c e
  exact ⟨a,b,c,e⟩

theorem Room.size (r : Room Y s O δ A) {K : ℝ} (p : ‖s.v (S.L i)‖ ≤ K) :
    ‖s.v (Y.1 i)‖ ≤ K+1 := by
  rw [← sub_add_cancel (s.v (Y.1 i)) (s.v (S.L i))]
  exact (norm_add_le _ _).trans ((add_le_add (r.direction _) p).trans_eq (add_comm _ _))

theorem Room.grad (r : Room Y s O δ A) (p : ‖s.Q (S.L i) O-P‖ ≤ ε) :
    ‖s.Q (Y.1 i) O-P‖ ≤ δ+ε :=
  (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add (r.gradient _) p)

theorem Room.res (r : Room Y s O δ A) (p : ‖s.A (S.L i) O-P‖ ≤ ε) :
    ‖s.A (Y.1 i) O-P‖ ≤ δ+ε :=
  (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add (r.residual _) p)

end
end Voronoi.Exposure
