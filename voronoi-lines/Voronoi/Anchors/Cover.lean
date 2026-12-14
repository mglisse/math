import Voronoi.Log.Heavy
import Voronoi.Exponent.Grouping

/-!
# Colored sets of preferred parents in a finite metric space
-/

namespace Voronoi.Anchors

open Finset Exponent Exponent.Count Exponent.Spatial Log
open scoped Classical
noncomputable section

variable {E ι α β : Type} [MetricSpace E] {S T U A : Finset E} {x y z : E}
variable {K a b R : ℝ} {D B h n m t u j k r : ℕ}

def Separate (S : Finset E) (a : ℝ) :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → a ≤ dist x y

theorem Separate.local_count (g : Separate S a) (pack : Packing E K D)
    (pa : 0 < a) (x : E) (sub : T ⊆ S) (close : ∀ y ∈ T, dist y x ≤ K*a) :
    T.card ≤ D*2 := by
  refine pack 2 a pa x T close ?_
  intro U inc card
  obtain ⟨y,hy,z,hz,ne⟩ := one_lt_card.mp (show 1 < U.card by omega)
  linarith only [g y (sub (inc hy)) z (sub (inc hz)) ne,dist_le hy hz,nonneg U]

theorem extend (pa : 0 < a) (sub : T ⊆ S) (sep : Separate T a) :
    ∃ U : Finset E, T ⊆ U ∧ U ⊆ S ∧ Separate U a ∧ ∀ x ∈ S, ∃ y ∈ U, dist y x ≤ a := by
  let C := S.powerset.filter fun U => T ⊆ U ∧ Separate U a
  obtain ⟨U,hu,g⟩ := exists_max_image C card
    ⟨T,mem_filter.mpr ⟨mem_powerset.mpr sub,Subset.rfl,sep⟩⟩
  obtain ⟨h,p,q⟩ := mem_filter.mp hu
  refine ⟨U,p,mem_powerset.mp h,q,?_⟩
  intro x hx
  by_contra! no
  have out : x ∉ U := fun m => (no x m).not_ge (by simpa using pa.le)
  have more : insert x U ∈ C := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hx (mem_powerset.mp h)),
      p.trans (subset_insert _ _),?_⟩
    intro y hy z hz d
    rcases mem_insert.mp hy with rfl|u <;> rcases mem_insert.mp hz with rfl|v
    · exact (d rfl).elim
    · rw [dist_comm]; exact (no _ v).le
    · exact (no _ u).le
    · exact q _ u _ v d
  have le := g _ more
  rw [card_insert_of_notMem out] at le
  omega

/-- Each distinguished center attracts the whole ball of radius 3a/8.
Elsewhere the parent need only be within distance a. -/
theorem parent (pa : 0 < a) (sub : T ⊆ S) (sep : Separate T a) :
    ∃ f : E → E, (∀ x ∈ S, f x ∈ S ∧ dist (f x) x ≤ a) ∧
      (∀ x ∈ S, ∀ y ∈ S, f x ≠ f y → a ≤ dist (f x) (f y)) ∧
      ∀ z ∈ T, ∀ x ∈ S, dist z x ≤ 3*a/8 → f x = z := by
  obtain ⟨U,p,q,d,u⟩ := extend pa sub sep
  have choose (x : E) (hx : x ∈ S) :
      ∃ y ∈ U, dist y x ≤ a ∧ ∀ z ∈ T, dist z x ≤ 3*a/8 → y = z := by
    by_cases h : ∃ z ∈ T, dist z x ≤ 3*a/8
    · obtain ⟨z,hz,w⟩ := h
      refine ⟨z,p hz,by linarith only [w,pa],?_⟩
      intro v hv b
      by_contra ne
      linarith only [sep z hz v hv ne,dist_triangle_right z v x,w,b,pa]
    obtain ⟨y,m,g⟩ := u x hx
    exact ⟨y,m,g,fun z t r => (h ⟨z,t,r⟩).elim⟩
  choose! f inside b near using choose
  exact ⟨f,fun x hx => ⟨q (inside _ hx),b x hx⟩,
    fun x hx y hy => d _ (inside _ hx) _ (inside _ hy),
    fun z hz x hx => near _ hx z hz⟩

structure Parents (S : Finset E) (D : ℕ) (a : ℝ) where
  code : E → ℕ
  bound : ∀ x ∈ S, code x < D
  up : ℕ → E → E
  mem : ∀ c x, x ∈ S → up c x ∈ S
  near : ∀ c x, x ∈ S → dist (up c x) x ≤ a
  apart : ∀ c x, x ∈ S → ∀ y ∈ S, up c x ≠ up c y → a ≤ dist (up c x) (up c y)
  attract : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, dist y x ≤ a/4 → dist z x ≤ a/4 →
    up (code x) y = up (code x) z

theorem parents (pack : Packing E 8 D) (pa : 0 < a) (S : Finset E) :
    Nonempty (Parents S (D*2+1) a) := by
  obtain ⟨f,p,d⟩ := thin S (a/8) (by positivity)
  let A := S.image f
  have sub : A ⊆ S := by
    intro x h
    obtain ⟨y,hy,rfl⟩ := mem_image.mp h
    exact (p y hy).1
  have sg : Separate A (a/8) := by
    intro x hx y hy
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
    exact d u hu v hv
  let G (x y : E) := dist y x ≤ a
  have low (x : E) (_ : x ∈ A) : (A.filter (G x)).card ≤ D*2 := by
    refine sg.local_count pack (by positivity) x (filter_subset _ _) ?_
    intro y h
    exact (show dist y x ≤ a from (mem_filter.mp h).2).trans_eq (by ring)
  obtain ⟨c,b,col⟩ := Grouping.color G (fun x y h => (dist_comm _ _).trans_le h) low
    (Subset.rfl : A ⊆ A)
  let T (k : ℕ) := A.filter fun x => c x = k
  have sep (k : ℕ) : Separate (T k) a := by
    intro x hx y hy ne
    obtain ⟨u,v⟩ := mem_filter.mp hx
    obtain ⟨w,r⟩ := mem_filter.mp hy
    exact (lt_of_not_ge (col _ w _ u ne.symm (r.trans v.symm))).le
  choose g h r l using fun k => parent pa ((filter_subset _ A).trans sub) (sep k)
  refine ⟨c ∘ f,fun _ hx => b _ (mem_image_of_mem f hx),g,fun k x hx => (h k x hx).1,
    fun k x hx => (h k x hx).2,r,?_⟩
  intro x hx y hy z hz v w
  have m : f x ∈ T ((c ∘ f) x) := mem_filter.mpr ⟨mem_image_of_mem f hx,rfl⟩
  have e := (p x hx).2
  exact (l _ _ m y hy (by linarith only [dist_triangle_right (f x) y x,v,e])).trans
    (l _ _ m z hz (by linarith only [dist_triangle_right (f x) z x,w,e])).symm

end
end Voronoi.Anchors
