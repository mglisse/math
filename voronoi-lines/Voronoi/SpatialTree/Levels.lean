import Voronoi.Anchors.Choose

/-!
# One nested net with levels covering a prescribed range
-/

namespace Voronoi.SpatialTree

open Finset Exponent Exponent.Count Exponent.Spatial Log Anchors
open scoped Classical
noncomputable section

variable {E ι α β γ δ : Type} [MetricSpace E] {S : Finset E} {x y z : E}
variable {K a b R : ℝ} {D B h n m t u j k r : ℕ}

/-- We keep all intermediate levels, even if a cell has a single child. -/
structure Levels (S : Finset E) extends Grid S where
  top : ℕ
  same : ∀ x ∈ S, ∀ y ∈ S, point top x = point top y
  travel : ∀ t u, t ≤ u → ∀ x ∈ S, dist (point u x) (point t x) ≤ 2*scale u

theorem travel {f : Grid S}
    (h : ∀ t x, x ∈ S → dist (f.point (t+1) x) (f.point t x) ≤ f.scale (t+1))
    (t u : ℕ) (s : t ≤ u) (x : E) (hx : x ∈ S) :
    dist (f.point u x) (f.point t x) ≤ 2*f.scale u := by
  induction u,s using Nat.le_induction with
  | base => rw [dist_self]; exact mul_nonneg (by norm_num) (f.pos _).le
  | succ u _ ih =>
    linarith only [dist_triangle (f.point (u+1) x) (f.point u x) (f.point t x),
      h u x hx,ih,f.step u,f.pos u]

theorem levels (S : Finset E) (pack : Packing E 8 D) (pa : 0 < a) (b : ℝ) :
    ∃ f : Levels S, f.scale 0 ≤ a ∧ b ≤ f.scale f.top := by
  obtain ⟨r,pr,sep⟩ := spacing S
  let c := min a r
  have pc := lt_min pa pr
  let P (t : ℕ) := Classical.choice (parents pack (zoom_pos pc (t+1)) S)
  have w : Separate S c :=
    fun x hx y hy d => (min_le_right _ _).trans (sep _ hx _ hy d)
  let f := Anchors.lift c pc _ S w P 0
  have h (t) (x : E) (hx : x ∈ S) :
      dist (f.point (t+1) x) (f.point t x) ≤ f.scale (t+1) :=
    (P t).near 0 _ (f.sub t _ hx)
  obtain ⟨m,hm⟩ := f.root
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (b/c) (by norm_num : (1:ℝ) < 16)
  have high : b ≤ f.scale n := ((div_lt_iff₀ pc).mp hn).le
  exact ⟨⟨f,max m n,fun x hx y hy => f.coarser (le_max_left _ _) (hm x hx y hy),travel h⟩,
    by change zoom c 0 ≤ a; simp [zoom,c],
    high.trans (f.grow (le_max_right _ _))⟩

namespace Levels

variable (f : Levels S)

theorem jump (l : t < u) : 16*f.scale t ≤ f.scale u :=
  (f.step t).symm.le.trans (f.grow l)

theorem strict : StrictMono f.scale := fun t _ h => by
  linarith only [f.jump h,f.pos t]

theorem select (l : f.scale 0 ≤ a) (h : a ≤ f.scale f.top) :
    ∃ t, t ≤ f.top ∧ f.scale t ≤ a ∧ a ≤ 16*f.scale t := by
  have ex : ∃ t, a ≤ f.scale t := ⟨_,h⟩
  have n := Nat.find_min' ex h
  have z := Nat.find_spec ex
  cases e : Nat.find ex with
  | zero =>
    rw [e] at z
    exact ⟨0,Nat.zero_le _,l,by linarith only [z,f.pos 0]⟩
  | succ t =>
    rw [e,f.step] at z
    exact ⟨t,by omega,le_of_not_ge (Nat.find_min ex (by omega : t < Nat.find ex)),z⟩

end Levels

end
end Voronoi.SpatialTree
