import Voronoi.Levels.Coordinates
import Voronoi.Arbitrary.Drawing

/-!
# Choosing one height for all points and all required pairs of gradients
-/

namespace Voronoi.Levels

open Exponent Exponent.Nearest Arbitrary Set Filter Finset
open scoped Classical Topology

variable {α : Type} {L B : α → Site R3} {S T U V : Finset α}
variable {i j k l : α} {x y z p v o : R3} {t r s : ℝ} {a b d m n G : ℕ}

variable {f g : R3 → ℝ} {u w : R3} {P : Finset R3}

theorem generic_vector {β : Type} [Fintype β] (p n : β → R3) (nz : ∀ i, n i ≠ 0) :
    ∃ o : R3, ∀ i, inner ℝ (p i-o) (n i) ≠ 0 := by
  obtain ⟨v,_,q⟩ := avoid_planes (Finset.univ.image n) (by
    intro w m
    obtain ⟨a,_,rfl⟩ := mem_image.mp m
    exact nz _)
  let r (i) := inner ℝ (p i) (n i) / inner ℝ v (n i)
  obtain ⟨s,h⟩ := (avoid_finite (Finset.univ.image r)).exists
  refine ⟨s • v,?_⟩
  intro i e
  apply h
  rw [inner_sub_left,real_inner_smul_left] at e
  exact mem_image.mpr ⟨i,mem_univ _,(div_eq_iff (q _ (mem_image_of_mem n
    (Finset.mem_univ i)))).mpr (sub_eq_zero.mp e)⟩

theorem oblique_all {β : Type} [Fintype β] (p u v : β → R3) :
    ∃ o : R3, ∀ i, Oblique o (p i) (u i) (v i) := by
  choose n nz g using fun i => common_normal (u i) (v i)
  obtain ⟨o,h⟩ := generic_vector p n nz
  exact ⟨o,fun i => ⟨n i,(g i).1,(g i).2,h i⟩⟩

noncomputable def axisSum (L : α → Site R3) (i j : α) (s : Bool) :=
  if s then (L i).u + (L j).u else (L i).u - (L j).u

noncomputable def force (L : α → Site R3) (x : R3) (i j : α) :=
  (L i).foot x - (L j).foot x

structure Ready (L : α → Site R3) (o x : R3) : Prop where
  gap : ∀ i j k, Oblique o x (force L x i j) (force L x i k)
  shared : ∀ i j k s, Oblique o x (axisSum L i j s) (force L x i k)

theorem ready [Fintype α] (L : α → Site R3) (P : Finset R3) :
    ∃ o, ∀ x ∈ P, Ready L o x := by
  let β := ↥P × α × α × α × Bool × Bool
  let a (b : β) := if b.2.2.2.2.1 then force L b.1 b.2.1 b.2.2.1
    else axisSum L b.2.1 b.2.2.1 b.2.2.2.2.2
  obtain ⟨o,h⟩ := oblique_all (β:=β) (fun b => b.1) a
    (fun b => force L b.1 b.2.1 b.2.2.2.1)
  exact ⟨o,fun x m => ⟨fun i j k => h (⟨x,m⟩,i,j,k,true,true),
    fun i j k s => h (⟨x,m⟩,i,j,k,false,s)⟩⟩

end Voronoi.Levels
