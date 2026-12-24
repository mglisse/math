import Voronoi.Arena.Hit

/-!
# The four-line comparison on a sublist of successful tests
-/

namespace Voronoi.Arena

open Finset Exponent Exponent.Nearest Departure
open scoped Classical
noncomputable section

variable {f : Frame R3} {A B t r s δ K M α θ : ℝ} {O X Y N P Q : R3}
variable {ι : Type} {L L' : ι → Site R3} {a b c d i j : ι}
variable {I V : Finset ι} {u v w : Site R3}
variable {n m k h : ℕ} {l z : Fin n → ℝ} {e : Fin m ↪o Fin n} {p q : Fin n}

open Filter Exposure
open scoped Topology
variable {S : Sample R3 (some h)} {Y₀ : Layout S} {Ω : Finset R3}
variable {a b c d : S.label} {W V : Finset S.label}

theorem Supply.reject (v : Supply S f l z Ω Y₀)
    (y : Good Y₀ (fun _ _ _ _ _ => True)) (o : O ∈ Ω)
    (u : Axial.Windows patternFormat l z) (many : patternFormat.count ≤ n)
    (x : Path S f l z O (Axial.stat f Y₀.1 l) a b c d)
    (p : ∀ k, Active S {a,b,c,d} f (l k) (z k) O) : False := by
  let V : Finset S.label := {a,b,c,d}
  have ma : a ∈ V := by simp [V]
  have mb : b ∈ V := by simp [V]
  have mc : c ∈ V := by simp [V]
  have md : d ∈ V := by simp [V]
  have ab : a ≠ b := fun e => x.colors (x.first.symm.trans (congrArg _ e))
  have cd : c ≠ d := fun e => x.colors ((congrArg _ e).trans x.last.symm)
  have before (k) {i j : S.label} (m : i ∈ V) (w : j ∈ V) (ne : i ≠ j)
      (g : Axial.stat f Y₀.1 l k i ≤ Axial.stat f Y₀.1 l k j) :=
    (v.panel.keeps k i (x.cap k _ m)).before (v.panel.keeps k j (x.cap k _ w))
      u (y.skew.different ne (show (Y₀.1 i).Same (Y₀.1 i) from ⟨rfl,.inl rfl⟩)
        (show (Y₀.1 j).Same (Y₀.1 j) from ⟨rfl,.inl rfl⟩)) g O
  let M := fun i => (Y₀.1 i).inUnits O 1
  have t := mul_pos (by norm_num : (0:ℝ) < 1000) tuned.pos
  have z₀ : Axial.Contest patternFormat l z f (M a) (M b) (M c) (M d)
      (1000*tolerance) (1000*tolerance) := by
    refine ⟨u,t,le_rfl,fun k => before k ma mb ab ((x.order k).1.trans (x.order k).2.1),
      fun k => before k ma mc x.ac (x.order k).1,fun k => before k mc mb x.cb (x.order k).2.1,
      fun k => before k mb md x.bd (x.order k).2.2,fun k => before k mc md cd
        ((x.order k).2.1.trans (x.order k).2.2),?_,?_⟩
    · intro k
      apply v.hit y o (p k) ma mb mc md x.ac x.cb.symm x.ad x.bd _ (x.left k)
      intro i g
      simp only [mem_insert,mem_singleton] at g
      rcases g with rfl|rfl|rfl|rfl <;> simp [x.first,x.last]
    intro k
    apply v.hit y o (p k) mc md mb ma x.cb x.bd.symm x.ac.symm x.ad.symm _ (x.right k)
    intro i g
    simp only [mem_insert,mem_singleton] at g
    rcases g with rfl|rfl|rfl|rfl <;> simp [x.first,x.last]
  obtain ⟨_,_,_,_,d₀⟩ := tuned.scales
  exact z₀.impossible d₀ many

end
end Voronoi.Arena
