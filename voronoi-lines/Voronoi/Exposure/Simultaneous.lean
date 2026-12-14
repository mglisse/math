import Voronoi.Exposure.Layout

/-!
# A common perturbation for all bounded tests
-/

namespace Voronoi.Exposure

open Finset Exponent Exponent.Nearest Set Filter
open scoped Classical Topology
noncomputable section

variable {α : Type} {L B : α → Site R3} {S T U V : Finset α}
variable {i j k l : α} {x y z p v w e : R3} {t r s : ℝ} {a b d m n G : ℕ}

open Fan

variable {S : Sample R3 (some d)} {W T U V : Finset S.label} {i j k l : S.label}
variable {Y : Layout S} {h : S.Hit W i j}

abbrev Safety (S : Sample R3 (some d)) :=
  Finset S.label → S.label → S.label → (S.label → Site R3) → R3 → Prop

variable {safe : Safety S}

def Turns (Y : Layout S) (W : Finset S.label) (i j : S.label)
    (V U : Finset S.label) (safe : Safety S) : Prop :=
  Available S W i j V → Available S W i j U →
  JoinedIn {p | Pair Y.1 i j (V ∩ U) p ∧ safe W i j Y.1 p}
    (Y.2 (W,i,j,V)) (Y.2 (W,i,j,U))

theorem turns (V U : Finset S.label)
    (keep : S.Hit W i j → ∀ᶠ z : (S.label → Site R3) × R3 in 𝓝 (S.L,S.X W),
      safe W i j z.1 z.2) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ᶠ B in 𝓝 S.L, Turns (layout S (t,B)) W i j V U safe := by
  by_cases a : Available S W i j V
  · by_cases b : Available S W i j U
    · have h := a.hit
      have g := (base h).join (aim a.view).choose_spec (aim b.view).choose_spec
        ((S.s.mark _ h.mem).wins.win h.left) (keep h)
      filter_upwards [g] with t u
      filter_upwards [u] with B v _ _
      simpa only [layout,reply,dif_pos a,dif_pos b] using v
    · exact Eventually.of_forall fun _ => Eventually.of_forall fun _ _ f => (b f).elim
  · exact Eventually.of_forall fun _ => Eventually.of_forall fun _ f => (a f).elim

structure Good (Y : Layout S) (safe : Safety S) : Prop where
  skew : Skew Y.1
  joins : ∀ W i j V U, Turns Y W i j V U safe

theorem Good.pair (g : Good Y safe) (a : Available S W i j V) :
    Pair Y.1 i j V (Y.2 (W,i,j,V)) := by
  simpa only [Finset.inter_self] using ((g.joins _ _ _ _ _ a a).source_mem).1

theorem Good.keeps (g : Good Y safe) (a : Available S W i j V) :
    safe W i j Y.1 (Y.2 (W,i,j,V)) :=
  ((g.joins _ _ _ _ _ a a).source_mem).2

theorem realize_joined {P : Layout S → Prop}
    (openP : ∀ᶠ Y in 𝓝 (start S), P Y)
    (keep : ∀ W i j, S.Hit W i j → ∀ᶠ z : (S.label → Site R3) × R3 in 𝓝 (S.L,S.X W),
      safe W i j z.1 z.2) :
    ∃ Y : Layout S, P Y ∧ Good Y safe := by
  have g : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ᶠ B in 𝓝 S.L,
      ∀ W i j V U, Turns (layout S (t,B)) W i j V U safe := by
    simp only [eventually_all]
    exact fun W i j V U => turns V U (keep W i j)
  have f := (converge S).eventually openP
  rw [nhds_prod_eq] at f
  obtain ⟨t,a,b⟩ := (g.and (f.curry.filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨B,⟨u,v⟩,q⟩ := mem_closure_iff_nhds.mp (generic_dense S.L) _ (a.and b)
  exact ⟨layout S (t,B),v,(show Generic B from q).skew,u⟩

theorem realize {P : Layout S → Prop} (h : ∀ᶠ Y in 𝓝 (start S), P Y) :
    ∃ Y : Layout S, P Y ∧ Good Y (fun _ _ _ _ _ => True) :=
  realize_joined h (fun _ _ _ _ => Eventually.of_forall fun _ => trivial)

end
end Voronoi.Exposure
