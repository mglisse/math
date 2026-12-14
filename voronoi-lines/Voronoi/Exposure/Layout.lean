import Voronoi.Exposure.Join
import Voronoi.Exponent.PairHits
import Voronoi.Perturb.Density

/-!
# A single layout of sites and pair witnesses for every finite test
-/

namespace Voronoi.Exposure

open Finset Exponent Exponent.Nearest Set Filter
open scoped Classical Topology
noncomputable section

variable {α : Type} {L B : α → Site R3} {S T U V : Finset α}
variable {i j k l : α} {x y z p v w e : R3} {t r s : ℝ} {a b d m n G : ℕ}

open Fan

abbrev Layout {d : ℕ} (S : Sample R3 (some d)) :=
  (S.label → Site R3) × (Finset S.label × S.label × S.label × Finset S.label → R3)

def start (S : Sample R3 (some d)) : Layout S :=
  (S.L,fun u => S.X u.1)

variable {S : Sample R3 (some d)} {W T U V : Finset S.label} {i j k l : S.label}
variable {Y : Layout S} {h : S.Hit W i j}

structure Available (S : Sample R3 (some d)) (W : Finset S.label) (i j : S.label)
    (V : Finset S.label) : Prop where
  hit : S.Hit W i j
  view : Visible S.L V (S.X W) i j

theorem base (h : S.Hit W i j) :
    Base S.L i j (S.X W) (grad S.L i j (S.X W)) := by
  have g : Recorded d S.L S.M S.X S.color := S.s.checks
  have p := sub_ne_zero.mpr (g.separate W h.mem i h.left j h.right h.ne)
  refine ⟨sub_eq_zero.mpr h.tie,?_⟩
  rw [real_inner_self_eq_norm_sq]
  exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr p)

def reply (S : Sample R3 (some d)) (B : S.label → Site R3) (t : ℝ)
    (W : Finset S.label) (i j : S.label) (V : Finset S.label) :=
  if a : Available S W i j V then
    respond B i j (S.X W) (grad S.L i j (S.X W)) t (aim a.view).choose
  else S.X W

def layout (S : Sample R3 (some d)) (z : ℝ × (S.label → Site R3)) : Layout S :=
  (z.2,fun u => reply S z.2 z.1 u.1 u.2.1 u.2.2.1 u.2.2.2)

theorem converge_one (S : Sample R3 (some d)) (W : Finset S.label)
    (i j : S.label) (V : Finset S.label) :
    Tendsto (fun z : ℝ × (S.label → Site R3) => reply S z.2 z.1 W i j V)
      (𝓝 (0,S.L)) (𝓝 (S.X W)) := by
  by_cases a : Available S W i j V
  · simp only [reply,dif_pos a,respond]
    have c := (base a.hit).around.self_of_nhds.1.tendsto
    dsimp only at c
    rw [(base a.hit).id] at c
    have e := (show ContinuousAt (fun z : ℝ × (S.label → Site R3) =>
        (z.2,S.X W + z.1 • (aim a.view).choose)) (0,S.L) by fun_prop).tendsto
    simp only [zero_smul,add_zero] at e
    refine Tendsto.comp (f:=fun z : ℝ × (S.label → Site R3) =>
        (z.2,S.X W + z.1 • (aim a.view).choose))
      (g:=fun z : (S.label → Site R3) × R3 =>
        correct z.1 i j (grad S.L i j (S.X W)) z.2)
      (y:=𝓝 (S.L,S.X W)) c e
  · simp only [reply,dif_neg a]
    exact tendsto_const_nhds

theorem converge (S : Sample R3 (some d)) :
    Tendsto (layout S) (𝓝 (0,S.L)) (𝓝 (start S)) := by
  unfold layout start
  refine Tendsto.prodMk_nhds continuousAt_snd.tendsto ?_
  exact tendsto_pi_nhds.mpr fun u => converge_one S u.1 u.2.1 u.2.2.1 u.2.2.2

end
end Voronoi.Exposure
