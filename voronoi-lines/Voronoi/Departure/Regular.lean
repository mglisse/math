import Voronoi.Departure.Turn

/-!
# Stability throughout an interval extends the order from its sample
-/

namespace Voronoi.Departure

open Finset Exponent Axial Reach
open scoped Classical
noncomputable section

variable {ι : Type} {a b c d i j h l y z : ι} {V : Finset ι} {E : Finset (ι × ι)}
variable {f : Frame R3} {L : ι → Site R3} {Z : ι → R3} {G F : ι → ι → Prop}
variable {n m q k p D : ℕ} {l₀ z₀ : Fin n → ℝ} {e : Fin m ↪o Fin n}
variable {P Q : Fin n → Prop} {s t x r w A H K ε δ : ℝ} {X Y O : R3}

open Book
variable {B : Book ι n} {u v o : Fin n} {U : ι → ι → ℝ}

open Set

theorem positive (g : ℝ → ℝ) (ct : Continuous g) (zero : ∀ t ∈ Icc x r, g t ≠ 0)
    (a : s ∈ Icc x r) (b : t ∈ Icc x r) (p : 0 ≤ g s) : 0 < g t := by
  by_contra! h
  rcases le_total s t with e|e
  · obtain ⟨y,m,w⟩ := intermediate_value_Icc' e ct.continuousOn ⟨h,p⟩
    exact zero _ (Icc_subset_Icc a.1 b.2 m) w
  · obtain ⟨y,m,w⟩ := intermediate_value_Icc e ct.continuousOn ⟨h,p⟩
    exact zero _ (Icc_subset_Icc b.1 a.2 m) w

namespace Book

def Regular (B : Book ι n) (i j : ι) (k : Fin n) :=
  B.order k i ≤ B.order k j →
    ∀ t ∈ B.range k, Pair B.f (B.L i) (B.L j) (B.Z i) t

namespace Valid
variable (g : B.Valid)
include g

theorem sample (u : Fin n) : 4*B.lo u ∈ B.range u :=
  ⟨by linarith only [g.spans.pos u],by linarith only [g.spans.margin u,g.spans.pos u]⟩

theorem time (v : t ∈ B.range u) : 0 < t := (g.spans.pos u).trans_le v.1
theorem end_time (v : t ∈ B.range u) : t ≤ 1 := v.2.trans (g.top _)
theorem before (lt : u < v) (a : s ∈ B.range u) (b : t ∈ B.range v) :
    s ≤ t := by linarith only [g.spans.separated lt a b,g.time a]

theorem near (m : i ∈ B.V) (a : t ∈ B.range u) : Angular.Small B.f (B.L i) tol t :=
  ⟨((g.cap m).trans g.small).trans tiny,(g.tilt _ m).trans (mul_le_mul tiny a.1 (g.spans.pos _).le
    (by norm_num [tol]))⟩

theorem stable (v : R3) :
    Usually 1 (fun k => ∀ t ∈ B.range k, B.f.Stable v t) :=
  one_loss (fun _ _ => g.spans.unique)

theorem regular (mi : i ∈ B.V) (mj : j ∈ B.V) (diff : B.route.label i ≠ B.route.label j) :
    Usually 2 (B.Regular i j) := by
  apply ((g.stable ((B.L j).u-(B.L i).u)).and
    (g.stable (offset (B.L i) (B.L j) (B.Z i)))).imp
  rintro k ⟨w,z⟩ le t ht
  refine ⟨⟨g.time ht,g.end_time ht,g.near mi ht,g.near mj ht,w _ ht,?_⟩,g.base mi,z _ ht⟩
  apply positive (fun t => view B.f t ((B.L j).u-(B.L i).u)) (by unfold view; fun_prop)
    _ (g.sample k) ht
  · rw [view_sub]
    exact sub_nonneg.mpr le
  intro t ht
  dsimp only
  rw [view_eq]
  exact Angular.distinct (g.near mj ht) (g.near mi ht)
    ⟨by norm_num [tol],by norm_num [tol],g.time ht,g.end_time ht,
      by rw [abs_zero]; exact mul_nonneg (by norm_num [tol]) (g.time ht).le⟩
    (w _ ht) (g.dir mj mi diff.symm)

theorem sign (reg : B.Regular i j u) (ord : B.order u i ≤ B.order u j)
    (a : s ∈ B.range u) (b : t ∈ B.range u)
    (p : 0 < view B.f s (offset (B.L i) (B.L j) (B.Z i))) :
    0 < view B.f t (offset (B.L i) (B.L j) (B.Z i)) := by
  let v := offset (B.L i) (B.L j) (B.Z i)
  apply positive (fun t => view B.f t v) (by unfold view; fun_prop) _ a b p.le
  intro l hl z
  have ps := g.time a
  have pl := g.time hl
  have d : |inner ℝ v B.f.N| + l * |inner ℝ v B.f.T| ≤ 2* |view B.f l v| :=
    (reg ord _ hl).stable
  dsimp only at z
  rw [z,abs_zero,mul_zero] at d
  have hn := abs_nonneg (inner ℝ v B.f.N)
  have ht := abs_nonneg (inner ℝ v B.f.T)
  have e : |inner ℝ v B.f.T| ≤ 0 := by
    apply nonpos_of_mul_nonpos_right _ pl
    linarith only [hn,d]
  have z' := view_abs_le v B.f ps.le
  change 0 < view B.f s v at p
  linarith only [z',p,le_abs_self (view B.f s v),d,mul_nonneg pl.le ht,
    mul_nonpos_of_nonneg_of_nonpos ps.le e]

theorem order_eq (same : B.route.label i = B.route.label j) (u : Fin n) :
    B.order u i = B.order u j := by
  unfold order stat
  rw [g.same same]

theorem affine : AngularCount.AffineOrder B.order := by
  have mono : Monotone B.lo := by
    intro i j ij
    rcases ij.eq_or_lt with rfl|e
    · exact le_rfl
    linarith only [g.before e (g.sample i) (g.sample j)]
  intro i j k l r a b x y
  unfold order stat view at x y ⊢
  rcases le_total (inner ℝ (B.L a).u B.f.T) (inner ℝ (B.L b).u B.f.T) with e|e
  · linarith only [x,mul_le_mul_of_nonneg_left e (sub_nonneg.mpr (mono l))]
  · linarith only [y,mul_le_mul_of_nonneg_left e (sub_nonneg.mpr (mono r))]

end Valid

theorem Edge.labels (h : B.Edge i j) : B.route.label i ≠ B.route.label j :=
  B.route.diff h.allowed

theorem Edge.diff (h : B.Edge i j) : i ≠ j := by
  rintro rfl
  exact (lt_irrefl (0:ℝ)) (by simpa only [len,dist_self] using h.pos)

theorem Contact.mem (c : B.Contact u i X w t x r) (g : B.Valid) : t ∈ B.range u :=
  ⟨by linarith only [g.spans.pos u,c.lower],by linarith only [g.spans.pos u,c.lower,c.upper]⟩

end Book

end
end Voronoi.Departure
