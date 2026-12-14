import Voronoi.Perturb.GridMoves

/-!
# The rank bound and exclusion of common feet at regular ties
-/

namespace Voronoi.Exponent

open Set Filter Finset Nearest
open scoped Classical Topology

variable {α E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {L B : α → Site E} {S T U : Finset α} {i j a b : α} {x y z : E}
variable {v w : α → E} {s t : ℝ} {m n : ℕ}

theorem Nearest.Regular.distinct (g : Regular L T x) (hi : i ∈ T) (hj : j ∈ T)
    (d : i ≠ j) : (L i).foot x ≠ (L j).foot x := by
  obtain ⟨_,h⟩ := g (fun k => if i = k then 1 else 0)
  intro e
  simpa [d,e] using h i hi j hj

theorem Nearest.Regular.affine_map (g : Regular L T x) (ne : T.Nonempty) :
    ∃ A : E × ℝ →ₗ[ℝ] (T → ℝ), Function.Surjective A ∧
      ∀ p j, A p j = inner ℝ ((L j).foot x) p.1 + p.2 := by
  obtain ⟨i,hi⟩ := ne
  let A : E × ℝ →ₗ[ℝ] (T → ℝ) :=
    { toFun := fun p j => inner ℝ ((L j).foot x) p.1 + p.2
      map_add' := by intros; ext; simp [inner_add_right]; ring
      map_smul' := by intros; ext; simp [real_inner_smul_right]; ring }
  refine ⟨A,?_,fun _ _ => rfl⟩
  intro c
  let f (k : α) := if h : k ∈ T then c ⟨k,h⟩ else 0
  obtain ⟨w,h⟩ := g f
  refine ⟨(w,f i - inner ℝ ((L i).foot x) w),?_⟩
  funext j
  change inner ℝ ((L j).foot x) w + (f i - inner ℝ ((L i).foot x) w) = _
  have e := h j j.property i hi
  have q : f j = c j := dif_pos j.property
  rw [inner_sub_left,q] at e
  linarith only [e]

theorem Nearest.Regular.card {L : α → Site R3} {x : R3} (g : Regular L T x) :
    T.card ≤ 4 := by
  by_cases ne : T.Nonempty
  · obtain ⟨A,onto,_⟩ := g.affine_map ne
    have b := A.finrank_range_le
    rw [LinearMap.range_eq_top.mpr onto] at b
    simpa [Module.finrank_prod,Module.finrank_pi] using b
  · simp [Finset.not_nonempty_iff_eq_empty.mp ne]

theorem common_normal (u v : R3) :
    ∃ r : R3, r ≠ 0 ∧ inner ℝ u r = 0 ∧ inner ℝ v r = 0 := by
  let A := ((innerSL ℝ u).prod (innerSL ℝ v)).toLinearMap
  have b : A.ker ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by simp [Module.finrank_prod])
  obtain ⟨r,h,e⟩ := Submodule.exists_mem_ne_zero_of_ne_bot b
  exact ⟨r,e,Prod.mk.inj (show (inner ℝ u r,inner ℝ v r) = (0,0) from h)⟩

theorem Site.normal_point (p : Site E) (t : ℝ) (orth : inner ℝ p.u x = 0) :
    p.foot (p.atStation t + x) = p.atStation t := by
  have e : p.station (p.atStation t + x) = t := by
    change inner ℝ p.u (p.atStation t + x) = _
    rw [inner_add_right,orth,add_zero]
    exact p.station_at t
  rw [Site.foot,e]

def Transverse (L : α → Site E) :=
  ∀ T x, x ∈ ties L T → (∀ i ∈ T, (L i).residual x ≠ 0) → Regular L T x

theorem Transverse.disjoint {L : α → Site R3} (h : Transverse L) (d : i ≠ j) (s t : ℝ) :
    (L i).atStation s ≠ (L j).atStation t := by
  intro e
  obtain ⟨r,ne,a,b⟩ := common_normal (L i).u (L j).u
  let p := (L i).atStation s
  have f (k : α) (hk : k ∈ ({i,j} : Finset α)) : (L k).foot (p+r) = p := by
    rcases Finset.mem_insert.mp hk with rfl|u
    · exact (L k).normal_point s a
    · rw [Finset.mem_singleton.mp u,show p = _ from e]
      exact (L j).normal_point t b
  have u (k : α) (hk : k ∈ ({i,j} : Finset α)) : (L k).residual (p+r) = r := by
    rw [Site.residual,f _ hk,add_sub_cancel_left]
  have w : p+r ∈ ties L {i,j} := by
    apply tied_sq_iff.mpr
    intro k hk l hl
    rw [Site.sqDist,Site.sqDist,u _ hk,u _ hl]
  have q := h _ _ w (fun k hk => by rw [u _ hk]; exact ne)
  have hi : i ∈ ({i,j} : Finset α) := by simp
  have hj : j ∈ ({i,j} : Finset α) := by simp
  exact q.distinct hi hj d ((f i hi).trans (f j hj).symm)

end Voronoi.Exponent
