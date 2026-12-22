import Voronoi.Local.Rows
import Voronoi.Anchors.Passage

/-!
# Choosing the last grid level of a diameter row
-/

namespace Voronoi.Local

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {S : Sample R3} {i j k l : Finset S.label} {x y u z z' x' y' : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ m : ℕ} {P : Angles} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {a t h w p g : Finset S.label → ℝ}
variable {f : ℕ → ℕ} {root : Finset S.label → Finset S.label}
open Breadth Paths
variable {tag : Keys S n} {axis : Fin n → R3}
variable {b : Frame R3} {B₁ B₂ : Site R3} {D₀ : R3} {α β γ : ℝ}
variable {A₀ : Finset R3} {C₀ : Finset S.label → Finset R3} {r₀ : Finset S.label → ℕ}
variable {F₀ : Finset (Finset S.label)} {o : Finset S.label → Finset S.label}
open Stations

theorem last_level (g : Anchors.Grid A₀) (e : g.scale 0 ≤ d) :
    ∃ k, g.scale k ≤ d ∧ d < 16*g.scale k := by
  obtain ⟨i,h⟩ := pow_unbounded_of_one_lt (d/g.scale 0) (by norm_num : (1:ℝ) < 16)
  have eq : g.scale i = 16^i*g.scale 0 := by
    clear h
    induction i with
    | zero => simp
    | succ i ih => rw [g.step,ih,pow_succ']; ring
  rw [div_lt_iff₀ (g.pos 0),← eq] at h
  have ex : ∃ t, d < 16*g.scale t := ⟨i,by linarith only [h,g.pos i]⟩
  refine ⟨Nat.find ex,?_,Nat.find_spec ex⟩
  rcases Nat.eq_zero_or_pos (Nat.find ex) with z|z
  · exact z.symm ▸ e
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero z.ne'
  rw [hj,g.step]
  exact le_of_not_gt (Nat.find_min ex (by omega : j < Nat.find ex))

theorem below_level (g : Anchors.Grid A₀) (u : g.scale n ≤ d) (v : d < 16*g.scale m) :
    n ≤ m := by
  by_contra! deny
  have e := g.grow (Nat.succ_le_of_lt deny)
  rw [g.step] at e
  exact v.not_ge (e.trans u)

theorem padded_at (g : Anchors.Grid A₀) (mi : i ∈ S.M)
    (pad : g.Padded (Anchors.feet S i) (S.d i)) :
    ∃ n : ℕ, ∃ z, g.scale n ≤ 256*row S i ∧ 256*row S i < 16*g.scale n ∧
      ∀ x ∈ i, g.point n (S.Q i x) = z := by
  obtain ⟨l,u,b⟩ := pad
  have e : g.scale l ≤ 256*row S i := by linarith only [u,(limits mi).2]
  obtain ⟨n,d,p⟩ := last_level g ((g.grow (Nat.zero_le _)).trans e)
  obtain ⟨x,hx,_⟩ := (S.s.mark _ mi).attained
  refine ⟨n,g.point n (S.Q i x),d,p,fun y hy => g.coarser (below_level g e p) ?_⟩
  exact b _ (Anchors.mem_feet hy) _ (Anchors.mem_feet hx)

theorem choose_cells (g : Anchors.Grid A₀)
    (sub : ∀ i ∈ S.M, Anchors.feet S i ⊆ A₀)
    (pad : ∀ i ∈ S.M, g.Padded (Anchors.feet S i) (S.d i)) :
    ∃ C₀, Cells S C₀ := by
  choose! k z hi lo same using fun i mi => padded_at g mi (pad i mi)
  let C₀ := fun i => A₀.filter fun X => g.point (k i) X = z i
  refine ⟨C₀,?_,?_,?_,A₀,g,?_⟩
  · intro i mi x hx
    exact mem_filter.mpr ⟨sub _ mi (Anchors.mem_feet hx),same _ mi _ hx⟩
  · intro i mi j mj X hx hy h
    have le := below_level g ((hi i mi).trans (mul_le_mul_of_nonneg_left h
      (by norm_num : (0:ℝ) ≤ 256))) (lo j mj)
    intro Y m
    obtain ⟨u,v⟩ := mem_filter.mp m
    exact mem_filter.mpr ⟨u,(g.coarser le (v.trans (mem_filter.mp hx).2.symm)).trans
      (mem_filter.mp hy).2⟩
  · intro i mi X hx Y hy
    obtain ⟨u,v⟩ := mem_filter.mp hx
    obtain ⟨b,w⟩ := mem_filter.mp hy
    have d := g.near (k i) X u
    have e := g.near (k i) Y b
    rw [v,dist_comm] at d
    rw [w] at e
    linarith only [dist_triangle X (z i) Y,d,e,hi i mi,(limits mi).1]
  intro i mi
  exact ⟨k i,z i,by linarith only [lo i mi],rfl⟩

theorem Cells.sub (v : Cells S C₀) (l : I ⊆ S.M) : Cells (S.within I l) C₀ := by
  obtain ⟨Z,g,u⟩ := v.grid
  exact ⟨fun _ m => v.mem _ (l m),fun _ m _ b => v.nested _ (l m) _ (l b),
    fun _ m => v.near _ (l m),Z,g,fun _ m => u _ (l m)⟩

end
end Voronoi.Local
