import Voronoi.Breadth.Cells

/-!
# Choosing the largest cell claimed at a point
-/

namespace Voronoi.Breadth

open Finset Exponent Exponent.Count Exponent.Spatial Anchors
open scoped Classical
noncomputable section

variable {E ι : Type} [MetricSpace E] {A T U : Finset E} {M : Finset ι}
variable {f : Grid A} {l : E → ℕ} {d : ι → ℝ} {V : ι → Finset E}
variable {x y z : E} {i j : ι} {t D b k n r : ℕ} {a s h B K : ℝ}

/-- The level below a cutoff, with the singleton partition as a fallback. -/
theorem stop (f : Grid A) (a : ℝ) :
    ∃ t, a ≤ 16*f.scale t ∧ (t = 0 ∨ f.scale t ≤ a) := by
  obtain ⟨i,h⟩ := pow_unbounded_of_one_lt (a/f.scale 0) (by norm_num : (1:ℝ) < 16)
  have eq : f.scale i = 16^i*f.scale 0 := by
    clear h
    induction i with
    | zero => simp
    | succ i ih => rw [f.step,ih,pow_succ']; ring
  rw [div_lt_iff₀ (f.pos 0),← eq] at h
  have ex : ∃ t, a < 16*f.scale t := ⟨i,by linarith only [h,f.pos i]⟩
  refine ⟨Nat.find ex,(Nat.find_spec ex).le,?_⟩
  rcases Nat.eq_zero_or_pos (Nat.find ex) with e|e
  · exact .inl e
  obtain ⟨j,ej⟩ := Nat.exists_eq_succ_of_ne_zero e.ne'
  have u := Nat.find_min ex (m:=j) (by omega)
  exact .inr (by rw [ej,f.step]; exact le_of_not_gt u)

def Meets (f : Grid A) (V : ι → Finset E) (q : ι → ℕ) (x : E) (i : ι) :=
  ∃ y ∈ V i, f.point (q i) y = f.point (q i) x

structure Claims (f : Grid A) (M : Finset ι) (V : ι → Finset E)
    (d : ι → ℝ) (h : ℝ) where
  q : ι → ℕ
  owner : E → ι
  size : ∀ i, h*d i ≤ 16*f.scale (q i)
  small : ∀ i, q i = 0 ∨ f.scale (q i) ≤ h*d i
  here : ∀ x ∈ A, owner x ∈ M
  atCell : ∀ x ∈ A, Meets f V q x (owner x)
  largest : ∀ x ∈ A, ∀ i ∈ M, Meets f V q x i → q i ≤ q (owner x)

namespace Claims

theorem uniform [Nonempty ι] (f : Grid (M.biUnion V)) (d : ι → ℝ) (h : ℝ) :
    ∃ p : Claims f M V d h, ∀ i j, d i = d j → p.q i = p.q j := by
  choose pick a b using fun s => stop f (h*s)
  let q := pick ∘ d
  have ok (x) (hx : x ∈ M.biUnion V) : ∃ j ∈ M, Meets f V q x j ∧
      ∀ i ∈ M, Meets f V q x i → q i ≤ q j := by
    obtain ⟨i,m,p⟩ := mem_biUnion.mp hx
    obtain ⟨j,l,u⟩ := exists_max_image (M.filter (Meets f V q x)) q
      ⟨i,mem_filter.mpr ⟨m,x,p,rfl⟩⟩
    exact ⟨j,(mem_filter.mp l).1,(mem_filter.mp l).2,fun _ n z => u _ (mem_filter.mpr ⟨n,z⟩)⟩
  choose! w e c l using ok
  exact ⟨⟨q,w,fun i => a (d i),fun i => b (d i),e,c,l⟩,fun _ _ l => congrArg pick l⟩

theorem make [Nonempty ι] (f : Grid (M.biUnion V)) (d : ι → ℝ) (h : ℝ) :
    Nonempty (Claims f M V d h) := by
  obtain ⟨p,_⟩ := uniform f d h
  exact ⟨p⟩

variable (p : Claims f M V d h)

def level (x : E) := p.q (p.owner x)

theorem lower (m : x ∈ A) (n : i ∈ M) (b : x ∈ V i) :
    h*d i ≤ 16*f.scale (p.level x) :=
  (p.size i).trans (mul_le_mul_of_nonneg_left
    (f.grow (p.largest _ m i n ⟨x,b,rfl⟩)) (by norm_num))

theorem inherit_level (m : x ∈ A) (n : y ∈ A)
    (g : f.point (p.level x) x = f.point (p.level x) y) :
    p.level x ≤ p.level y := by
  obtain ⟨z,a,e⟩ := p.atCell _ m
  exact p.largest _ n _ (p.here _ m) ⟨z,a,e.trans g⟩

theorem levels : Levels f p.level := by
  intro x m y n t a b e
  exact le_antisymm (p.inherit_level m n (f.coarser a e))
    (p.inherit_level n m (f.coarser b e.symm))

theorem assign (sub : ∀ j ∈ M, V j ⊆ A) (ph : 0 < h) (ha : h ≤ 1) (u : i ∈ M)
    (ne : (V i).Nonempty) (fit : f.Padded (V i) (d i)) :
    ∃ j ∈ M, (i = j ∨ (128*d i < h*d j ∧
      ∃ y ∈ V j, ∀ x ∈ V i, dist x y ≤ 4*h*d j)) ∧ ∀ x ∈ V i,
      h*d j ≤ 16*f.scale (p.level x) ∧ f.scale (p.level x) ≤ 128*d j := by
  obtain ⟨x,m,g⟩ := exists_max_image (V i) p.level ne
  have v := sub _ u m
  rcases le_or_gt (f.scale (p.level x)) (128*d i) with e|e
  · exact ⟨i,u,.inl rfl,fun y n =>
      ⟨p.lower (sub _ u n) u n,(f.grow (g _ n)).trans e⟩⟩
  obtain ⟨t,a,b⟩ := f.single fit e
  have z : f.scale (p.level x) ≤ h*d (p.owner x) :=
    (p.small (p.owner x)).resolve_left (show p.level x ≠ 0 by omega)
  have l (y) (n : y ∈ V i) : p.level y = p.level x :=
    le_antisymm (g _ n) (p.inherit_level v (sub _ u n) (f.coarser a.le (b _ m _ n)))
  refine ⟨p.owner x,p.here _ v,.inr ⟨e.trans_le z,?_⟩,?_⟩
  · obtain ⟨y,h₁,h₂⟩ := p.atCell _ v
    refine ⟨y,h₁,fun w n => ?_⟩
    have r := f.near (p.level x) y (sub _ (p.here _ v) h₁)
    rw [show f.point (p.level x) y = f.point (p.level x) x from h₂,f.coarser a.le (b _ m _ n)] at r
    linarith only [r,z,f.near (p.level x) w (sub _ u n),
      dist_triangle_left w y (f.point (p.level x) w)]
  intro y n
  rw [l _ n]
  refine ⟨p.size _,?_⟩
  have q : 0 < d (p.owner x) := pos_of_mul_pos_right
    (lt_of_lt_of_le (f.pos _) z) ph.le
  linarith only [z,mul_le_mul_of_nonneg_right ha q.le,q]

end Claims

end
end Voronoi.Breadth
