import Voronoi.Envelope.Cells

/-!
# Isolated meetings of endpoint graphs, including a flat constraint
-/

namespace Voronoi.Envelope

open Finset Filter Exponent
open scoped Classical Topology
noncomputable section

variable {α : Type} {S : Finset α} {a b c k x : α}
variable {d e t u v w z l h : ℝ} {M T : Finset ℝ} {m n p q r s : ℕ}
variable {C : Sheet} {P Q : Obstacle} {L : α → Obstacle}

open RealAlgebra.Context

/-- Isolation is relative to the pair of equality sets. -/
def Alone (P Q : Obstacle) (t z : ℝ) :=
  ∀ᶠ y : ℝ × ℝ in 𝓝 (t,z), P.test y.1 y.2 = 0 → Q.test y.1 y.2 = 0 → y = (t,z)

def Touch (P Q : Obstacle) (d e t z : ℝ) :=
  Together P Q d e t z ∧
  ∀ᶠ y : ℝ × ℝ in 𝓝 (t,z), Together P Q d e y.1 y.2 → y = (t,z)

theorem Alone.touch (p : Alone P Q t z) (m : Together P Q d e t z) :
    Touch P Q d e t z := by
  refine ⟨m,?_⟩
  exact Eventually.mono p fun _ i v => i v.1.1 v.2.1

theorem Touch.replace {A B : Obstacle} (p : Touch P Q d e t z)
    (a : Same P A d t) (b : Same Q B e t) : Touch A B d e t z := by
  have m := p.1
  unfold Together at m
  rw [a.now,b.now] at m
  have f : Tendsto Prod.fst (𝓝 (t,z)) (𝓝 t) := continuous_fst.continuousAt
  refine ⟨m,?_⟩
  filter_upwards [p.2,f.eventually a,f.eventually b] with y eq x w
  unfold Together at *
  rw [← x,← w]
  exact eq

theorem Touch.nonflat (p : Touch P Q d e t z) : d ≠ 0 ∨ e ≠ 0 := by
  by_contra! h
  obtain ⟨rfl,rfl⟩ := h
  have f : Tendsto (fun u : ℝ => (t,u)) (𝓝[>] z) (𝓝 (t,z)) :=
    tendsto_const_nhds.prodMk_nhds nhdsWithin_le_nhds
  obtain ⟨w,a,g⟩ := ((eventually_mem_set.mpr
    (self_mem_nhdsWithin : Set.Ioi z ∈ 𝓝[>] z)).and (f.eventually p.2)).exists
  have m : Together P Q 0 0 t w :=
    ⟨EndAt.all (p.1.1.2.1 rfl),EndAt.all (p.1.2.2.1 rfl)⟩
  exact (show z < w from a).ne (congrArg Prod.snd (g m)).symm

theorem Touch.single (p : Touch P Q d e t z) (g : Together P Q d e t w) : z = w :=
  p.nonflat.elim (fun h => EndAt.single p.1.1 g.1 h) fun h => EndAt.single p.1.2 g.2 h

theorem Touch.cut (p : Touch P Q d e t z) (h : ChoiceOff (Together P Q d e) M) :
    t ∈ M := by
  by_contra nt
  obtain ⟨a,b,ha,hb,c⟩ := clear_box nt
  have first : t ∈ Set.Icc a b := ⟨ha.le,hb.le⟩
  obtain ⟨Y,f,g⟩ := h c ⟨t,first,z,p.1⟩
  have m : Set.Icc a b ∈ 𝓝[>] t :=
    mem_of_superset (Icc_mem_nhdsGT hb) (Set.Icc_subset_Icc ha.le le_rfl)
  have v := ((f t first).mono_of_mem_nhdsWithin m).tendsto
  rw [← p.single (g t first)] at v
  have l : Tendsto (fun u => (u,Y u)) (𝓝[>] t) (𝓝 (t,z)) :=
    Tendsto.prodMk_nhds nhdsWithin_le_nhds v
  obtain ⟨u,i,o,w⟩ := ((eventually_mem_set.mpr (Ioc_mem_nhdsGT hb)).and
    ((eventually_mem_set.mpr m).and (l.eventually p.2))).exists
  exact (show t < u from i.1).ne (congrArg Prod.fst (w (g u o))).symm

end
end Voronoi.Envelope
