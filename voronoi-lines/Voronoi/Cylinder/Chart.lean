import Voronoi.Cylinder.Trials

/-!
# Ordered direction comparisons on whole intervals
-/

namespace Voronoi.Cylinder

open Finset Exponent Departure Reach
open Axial (view)
open scoped Classical
noncomputable section

variable {ι : Type} {a b c d i j k : ι} {V : Finset ι} {E : Finset (ι × ι)}
variable {f g : Frame R3} {L L' : ι → Site R3} {Z : ι → R3} {h : Site R3}
variable {n m q l : ℕ} {l₀ z₀ : Fin n → ℝ} {e : Fin m ↪o Fin n}
variable {s t x y r w A H K B D U R M S ε δ θ η ρ σ α β τ γ : ℝ}
variable {X Y O Q N T W p u v z : R3}
variable {C : Gauge} {G : ι → ι → Prop} {u₀ v₀ : Fin n}

open Set

structure Chart (V : Finset ι) (L : ι → Site R3) (f : Frame R3) (l₀ z₀ : Fin n → ℝ) : Prop where
  windows : Axial.Windows patternFormat l₀ z₀
  top : ∀ k, z₀ k ≤ 1
  dir : ∀ ⦃i j⦄, i ∈ V → j ∈ V → i ≠ j → (L i).u ≠ (L j).u
  axis : ∀ ⦃i⦄, i ∈ V → ‖(L i).u-f.e‖ ≤ cap
  tilt : ∀ k, ∀ ⦃i⦄, i ∈ V → |inner ℝ (L i).u f.N| ≤ cap*l₀ k

def Regular (f : Frame R3) (O : R3) (i j : Site R3) (A B : ℝ) :=
  ∀ t ∈ Icc A B, Pair f i j (i.foot O) t

namespace Chart
variable (h₀ : Chart V L f l₀ z₀)
include h₀

theorem sub (e : Fin m ↪o Fin n) : Chart V L f (l₀ ∘ e) (z₀ ∘ e) :=
  ⟨h₀.windows.sub e,fun _ => h₀.top _,h₀.dir,h₀.axis,fun _ => h₀.tilt _⟩

theorem regular (O : R3) (mi : i ∈ V) (mj : j ∈ V) (ne : i ≠ j)
    (ord : ∀ k, Axial.stat f L l₀ k i ≤ Axial.stat f L l₀ k j) :
    Usually 2 (fun k => Regular f O (L i) (L j) (l₀ k) (z₀ k)) := by
  let Z := fun i => (L i).foot O
  let A : Book ι n := ⟨V,L,Z,f,l₀,z₀,fun _ _ _ => O,fun _ _ _ => 0,
    Route.single V Z,cap,fun _ => 1⟩
  have tilt (k) ⦃i⦄ (m : i ∈ V) : |inner ℝ (L i).u f.N| ≤ accuracy*l₀ k :=
    (h₀.tilt k m).trans (mul_le_mul_of_nonneg_right small (h₀.windows.pos _).le)
  have g : A.Valid := by
    refine ⟨h₀.windows.toSpans,h₀.top,fun _ _ => foot_foot _ _,fun _ _ e => congrArg L e,
      h₀.dir,cap_pos,small,h₀.axis,tilt,h₀.windows.room,steady 1,?_,fun _ => .inl rfl⟩
    intro k t ht
    refine ⟨le_rfl,by change cap*1 ≤ accuracy; rw [mul_one]; exact small,?_⟩
    intro i m
    change |inner ℝ (L i).u f.N| * 1 ≤ _
    rw [mul_one]
    exact (tilt k m).trans (mul_le_mul_of_nonneg_left ht.1 accurate.le)
  exact (g.regular mi mj ne).imp (fun k v => v (ord k))

theorem rotate (mc : c ∈ V) : ∃ g : Frame R3, g.e = (L c).u ∧
    ∀ k, Axial.Tilt f g (4*l₀ k) cap := by
  obtain ⟨g,axis,n,t⟩ := Axial.rotate (h₀.axis mc)
    (limit.trans (tuned.tiny.trans (by norm_num [Axial.tol])))
  refine ⟨g,axis,fun k => ⟨by linarith only [h₀.windows.pos k],
    by linarith only [h₀.windows.size k,h₀.windows.pos k],
    cap_pos,limit.trans tuned.tiny,?_,t⟩⟩
  linarith only [n,h₀.tilt k mc,mul_pos cap_pos (h₀.windows.pos k)]

theorem before (mi : i ∈ V) (mj : j ∈ V) (ne : i ≠ j)
    (tilt : Axial.Tilt f g (4*l₀ u₀) cap)
    (size : η ≤ 1000*tolerance)
    (ai : ‖(L i).u-g.e‖ ≤ η) (aj : ‖(L j).u-g.e‖ ≤ η)
    (le : Axial.stat f L l₀ u₀ i ≤ Axial.stat f L l₀ u₀ j) (Z : R3) :
    Axial.Before g ((L i).inUnits Z 1) ((L j).inUnits Z 1) (4*l₀ u₀) η (1000*tolerance) := by
  have t : Axial.Tilt f g (4*l₀ u₀) tolerance :=
    ⟨tilt.pos,tilt.size,tuned.pos,tuned.tiny,tilt.north.trans
      (by linarith only [mul_le_mul_of_nonneg_right limit tilt.pos.le]),
      tilt.east.trans (by linarith only [limit])⟩
  have test {a} (h : a ∈ V) : |inner ℝ (L a).u f.N| ≤ tolerance*(4*l₀ u₀) := by
    linarith only [h₀.tilt u₀ h,mul_le_mul_of_nonneg_right limit (h₀.windows.pos u₀).le,
      mul_pos tuned.pos (h₀.windows.pos u₀)]
  exact t.before size aj ai (test mj) (test mi) (h₀.dir mj mi ne.symm) le

end Chart

end
end Voronoi.Cylinder
