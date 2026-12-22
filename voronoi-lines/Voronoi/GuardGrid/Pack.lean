import Voronoi.GuardGrid.Boundary

/-!
# A uniform bound on the number of crossing groups
-/

namespace Voronoi.GuardGrid

open Finset Exponent Exponent.Count Exponent.Spatial Anchors
open scoped Classical
noncomputable section

variable {E ι : Type} [MetricSpace E] {A : Finset E} {M : Finset ι}
variable {f : Grid A} {P : ι → E} {d : ι → ℝ} {β : ι → ℤ} {G : ι → E → Prop} {α K s : ℝ}
variable {i j l u v : ι} {x y z : E} {t a D b n r : ℕ}
variable {g : ι → ι} {w : E → ℕ}

variable {κ : Type} {T : Finset κ} {a₀ : κ → ι}

namespace Network
variable (c : Network f M P d β G α g)
include c

theorem unique (p : Covers f M P d G α g t z i)
    (q : Covers f M P d G α g t z j) : g i = g j := by
  obtain ⟨u,m,h,x,v,n,y,a⟩ := p
  obtain ⟨u',m',h',x',v',n',y',a'⟩ := q
  have b : β u = β v := (c.bands m).trans ((congrArg β (x.trans y.symm)).trans (c.bands n).symm)
  have b' : β u' = β v' := (c.bands m').trans ((congrArg β (x'.trans y'.symm)).trans (c.bands n').symm)
  have le : β u' ≤ β v := ((a u' m' h').bounds c.toScene n m').1
  have ge : β v ≤ β u' := by
    rw [← b,b']
    exact ((a' u m h).bounds c.toScene n' m).1
  exact y.symm.trans ((c.same v n u' m' ⟨le_antisymm ge le,.inr (.inl (a u' m' h'))⟩).trans x')

theorem packing (pack : Packing E ((2+2/α)*512/α) D)
    (inj : Set.InjOn (g ∘ a₀) (↑T : Set κ))
    (p : ∀ i ∈ T, Local f M P d α g t z (a₀ i)) : T.card ≤ D*2 := by
  rcases T.eq_empty_or_nonempty with rfl|⟨k,_⟩
  · simp
  letI : Nonempty ι := ⟨a₀ k⟩
  choose! i m eq l b using p
  let U := T.image (P ∘ i)
  let r := α*f.scale t/512
  have pos : 0 < r := div_pos (mul_pos c.low (f.pos _)) (by norm_num)
  have apart (u) (h : u ∈ T) (v) (q : v ∈ T) (e : u ≠ v) :
      r < dist (P (i u)) (P (i v)) := by
    have diff : g (i u) ≠ g (i v) :=
      fun w => e (inj h q ((eq u h).symm.trans (w.trans (eq v q))))
    refine lt_of_le_of_lt ?_ (c.apart (m _ h) (m _ q) diff)
    unfold r
    linarith only [mul_le_mul_of_nonneg_left (l _ h) c.low.le,
      mul_le_mul_of_nonneg_left (le_max_left (d (i u)) (d (i v))) c.low.le]
  have sep : Separate U r := by
    intro x hx y hy d
    obtain ⟨u,h,rfl⟩ := mem_image.mp hx
    obtain ⟨v,q,rfl⟩ := mem_image.mp hy
    exact (apart u h v q (fun e => d (congrArg _ e))).le
  have count : T.card = U.card := by
    refine (card_image_iff.mpr ?_).symm
    intro u h v q e
    by_contra x
    have t := apart u h v q x
    change P (i u) = P (i v) at e
    rw [e,dist_self] at t
    exact pos.not_gt t
  rw [count]
  refine sep.local_count pack pos z (Subset.refl _) ?_
  rintro _ m
  obtain ⟨u,h,rfl⟩ := mem_image.mp m
  apply (b _ h).trans_eq
  unfold r
  have low := c.low.ne'
  field_simp

theorem bound (pack : Packing E ((2+2/α)*512/α) D)
    (inj : Set.InjOn (g ∘ a₀) (↑T : Set κ))
    (mem : ∀ i ∈ T, a₀ i ∈ M)
    (p : ∀ i ∈ T, ¬(f.point t (P (a₀ i)) = z ↔ f.point t (P (g (a₀ i))) = z)) :
    T.card ≤ D*2+1 := by
  let V := T.filter (fun i => Local f M P d α g t z (a₀ i))
  have sub : V ⊆ T := filter_subset _ _
  have x := c.packing pack (inj.mono (show (↑V : Set κ) ⊆ ↑T from sub))
    (t:=t) (z:=z) (fun _ m => (mem_filter.mp m).2)
  have y (i) (m : i ∈ T \ V) : Covers f M P d G α g t z (a₀ i) := by
    obtain ⟨h,n⟩ := mem_sdiff.mp m
    exact (c.crossing (mem _ h) (p i h)).resolve_left (fun q => n (mem_filter.mpr ⟨h,q⟩))
  have w : (T \ V).card ≤ 1 := card_le_one.mpr (fun _ u _ v =>
    inj (mem_sdiff.mp u).1 (mem_sdiff.mp v).1 (c.unique (y _ u) (y _ v)))
  have a := card_sdiff_add_card_eq_card sub
  omega

end Network

end
end Voronoi.GuardGrid
