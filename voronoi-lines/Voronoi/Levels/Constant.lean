import Voronoi.Levels.Order

/-!
# Local lexicographic minima have no nonconstant paths
-/

namespace Voronoi.Levels

open Exponent Exponent.Nearest Arbitrary Set Filter Finset
open scoped Classical Topology

variable {α : Type} {L B : α → Site R3} {S T U V : Finset α}
variable {i j k l : α} {x y z p v o : R3} {t r s : ℝ} {a b d m n G : ℕ}

open Frame

variable {W : Set R3} {f : R3 → ℝ} {P : R3 → R3 → Prop}

def LocalOrder (W : Set R3) (P : R3 → R3 → Prop) :=
  ∀ x ∈ W, ∀ᶠ y in 𝓝[W] x, P x y

theorem LocalOrder.le (h : LocalOrder W (Before f P)) (conn : IsPreconnected W)
    (c : Continuous f) (a : x ∈ W) (b : y ∈ W) : f x ≤ f y := by
  let Q (z : R3) := f x ≤ f z
  have g (z) (m : z ∈ W) : ∀ᶠ p in 𝓝[W] z, Q z ↔ Q p := by
    rcases le_or_gt (f x) (f z) with l|r
    · filter_upwards [h z m] with p e
      exact iff_of_true l (l.trans e.1)
    · filter_upwards [(c.continuousWithinAt (x:=z) (s:=W)).tendsto.eventually_lt_const r]
        with p e
      exact iff_of_false r.not_ge e.not_ge
  exact (conn.induction₂ (fun z p => Q z ↔ Q p) g
    (fun _ _ _ _ _ _ => Iff.trans) (fun _ _ _ _ => Iff.symm) a b).mp le_rfl

theorem LocalOrder.eq (h : LocalOrder W (Before f P)) (conn : IsPreconnected W)
    (c : Continuous f) (a : x ∈ W) (b : y ∈ W) : f x = f y :=
  le_antisymm (h.le conn c a b) (h.le conn c b a)

theorem LocalOrder.drop (h : LocalOrder W (Before f P)) (conn : IsPreconnected W)
    (c : Continuous f) : LocalOrder W P := by
  intro x a
  filter_upwards [self_mem_nhdsWithin,h x a] with y b e
  exact e.2 (h.eq conn c a b)

theorem low_joined (j : JoinedIn {p | Low o W p} x y) : x = y := by
  let A := Set.range j.somePath
  have conn : IsPreconnected A := isPreconnected_range j.somePath.continuous
  have l : x ∈ A := ⟨0,j.somePath.source⟩
  have r : y ∈ A := ⟨1,j.somePath.target⟩
  have m (z) (hz : z ∈ A) : Low o W z := by
    obtain ⟨t,rfl⟩ := hz
    exact j.somePath_mem _
  have g : LocalOrder A (Prefer o) := by
    intro z hz
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (m z hz).2] with p hp a
    exact a (m p hp).1
  unfold Prefer at g
  have h := g.drop conn (height_cont o)
  have f := h.drop conn (coord_cont _)
  have k := f.drop conn (coord_cont _)
  have a := h.eq conn (coord_cont _) l r
  have b := f.eq conn (coord_cont _) l r
  have d := k.eq conn (coord_cont _) l r
  unfold coord at a b d
  calc
    x = _ := euclidean.split x
    _ = _ := by rw [a,b,d]
    _ = y := (euclidean.split y).symm

end Voronoi.Levels
