import Voronoi.Exponent.Evidence

/-!
# A nested sequence of finite nets
-/

namespace Voronoi.Log

open Finset Exponent Exponent.Count
open scoped Classical

variable {α β γ ι κ : Type} {s t r d n m k b h q : ℕ}
open Spatial
variable {E : Type} [MetricSpace E] {S U V A : Finset E} {x y : E}
variable {K a : ℝ} {D B L : ℕ}

/-- A map to nearby points of a maximal separated subset of a finite metric space. -/
theorem thin (S : Finset E) (a : ℝ) (pa : 0 < a) :
    ∃ f : E → E, (∀ x ∈ S, f x ∈ S ∧ dist (f x) x ≤ a) ∧
      ∀ x ∈ S, ∀ y ∈ S, f x ≠ f y → a ≤ dist (f x) (f y) := by
  let ok (T : Finset E) := ∀ x ∈ T, ∀ y ∈ T, x ≠ y → a ≤ dist x y
  let all := S.powerset.filter ok
  have ne : all.Nonempty := ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp [ok]⟩⟩
  obtain ⟨T,ht,maximal⟩ := exists_max_image all card ne
  obtain ⟨sub,sep⟩ := mem_filter.mp ht
  have cover (x : E) (hx : x ∈ S) : ∃ y ∈ T, dist y x ≤ a := by
    by_contra! h
    have out : x ∉ T := fun e => (h x e).not_ge (by simpa using pa.le)
    have add : insert x T ∈ all := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hx (mem_powerset.mp sub)),?_⟩
      intro y hy z hz d
      rcases mem_insert.mp hy with rfl|u <;> rcases mem_insert.mp hz with rfl|v
      · exact (d rfl).elim
      · rw [dist_comm]; exact (h _ v).le
      · exact (h _ u).le
      · exact sep _ u _ v d
    have bound := maximal _ add
    rw [card_insert_of_notMem out] at bound
    omega
  choose! f hf near using cover
  exact ⟨f,fun x hx => ⟨mem_powerset.mp sub (hf x hx),near x hx⟩,
    fun x hx y hy => sep _ (hf x hx) _ (hf y hy)⟩

/-- A finite space has a positive minimum separation, with any value
allowed if there are no distinct pairs. -/
theorem spacing (S : Finset E) :
    ∃ a : ℝ, 0 < a ∧ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → a ≤ dist x y := by
  let W := (S ×ˢ S).filter fun z => z.1 ≠ z.2
  have mem {x y} (hx : x ∈ S) (hy : y ∈ S) (d : x ≠ y) : (x,y) ∈ W :=
    mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,d⟩
  rcases W.eq_empty_or_nonempty with zero|ne
  · exact ⟨1,one_pos,fun _ hx _ hy d =>
      (notMem_empty _ (zero ▸ mem hx hy d : _ ∈ (∅ : Finset (E × E)))).elim⟩
  obtain ⟨z,h,b⟩ := exists_min_image W (fun z => dist z.1 z.2) ne
  exact ⟨_,dist_pos.mpr (mem_filter.mp h).2,fun _ hx _ hy d => b _ (mem hx hy d)⟩

/-- The levels run from the finest to the coarsest. The maps need not
be nearest-center maps. Only the centers at a common level have to be
separated, and the partitions have to be nested. -/
structure NetTree (S : Finset E) where
  scale : ℕ → ℝ
  pos : ∀ t, 0 < scale t
  double : ∀ t, scale (t+1) = 2*scale t
  point : ℕ → E → E
  first : ∀ x, point 0 x = x
  sub : ∀ t x, x ∈ S → point t x ∈ S
  near : ∀ t x, x ∈ S → dist (point t x) x ≤ 2*scale t
  apart : ∀ t x, x ∈ S → ∀ y ∈ S, point t x ≠ point t y → scale t ≤ dist (point t x) (point t y)
  next : ∀ t x y, point t x = point t y → point (t+1) x = point (t+1) y

namespace NetTree

theorem exists_on (S : Finset E) : Nonempty (NetTree S) := by
  obtain ⟨a,pa,sep⟩ := spacing S
  let s (t : ℕ) := (2:ℝ)^t*a
  have p (t) : 0 < s t := by unfold s; positivity
  have eq (t) : s (t+1) = 2*s t := by unfold s; ring
  choose f move far using fun t => thin S (s (t+1)) (p _)
  let g : ℕ → E → E := Nat.rec id (fun t w => f t ∘ w)
  have mem (t : ℕ) (x : E) (hx : x ∈ S) : g t x ∈ S := by
    induction t with
    | zero => exact hx
    | succ t ih => exact (move t _ ih).1
  refine ⟨s,p,eq,g,fun _ => rfl,mem,?_,?_,fun t _ _ h => congrArg (f t) h⟩
  · intro t x hx
    induction t with
    | zero => exact (dist_self _).trans_le (by have := p 0; positivity)
    | succ t ih =>
      change dist (f t (g t x)) x ≤ _
      linarith only [dist_triangle (f t (g t x)) (g t x) x,(move t _ (mem t x hx)).2,ih,eq t]
  · rintro (_|t) x hx y hy ne
    · simpa [g,s] using sep x hx y hy ne
    · exact far t _ (mem t x hx) _ (mem t y hy) ne

variable (f : NetTree S)

theorem coarser {t u : ℕ} (le : t ≤ u) (e : f.point t x = f.point t y) :
    f.point u x = f.point u y := by
  induction u,le using Nat.le_induction with
  | base => exact e
  | succ u _ ih => exact f.next _ _ _ ih

theorem grow : Monotone f.scale := by
  apply monotone_nat_of_le_succ
  intro t
  linarith only [f.double t,f.pos t]

theorem root : ∃ t, ∀ x ∈ S, ∀ y ∈ S, f.point t x = f.point t y := by
  obtain ⟨t,h⟩ := pow_unbounded_of_one_lt (width S/f.scale 0) (by norm_num : (1:ℝ) < 2)
  have eq : f.scale t = 2^t*f.scale 0 := by
    clear h
    induction t with
    | zero => simp
    | succ t ih => rw [f.double,ih,pow_succ']; ring
  rw [div_lt_iff₀ (f.pos 0),← eq] at h
  refine ⟨t,fun x hx y hy => ?_⟩
  by_contra ne
  exact h.not_ge ((f.apart t x hx y hy ne).trans (dist_le (f.sub _ _ hx) (f.sub _ _ hy)))

end NetTree

end Voronoi.Log
