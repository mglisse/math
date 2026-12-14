import Voronoi.Rate.Slow
import Voronoi.Rate.Space

/-!
# Canonical choice in the closure of a bounded set
-/

namespace Voronoi.Rate

open RealAlgebra Polynomial Finset Filter Set
open scoped Classical Topology

variable {I J R S : Type*} [CommRing R] [CommRing S]
variable {A B : Type 1} {W : Type} [TopologicalSpace W]
variable {n m k : ℕ} {a b c d t x y z : ℝ}


open Context Exponent

namespace Forward

variable {β : Type} [Fintype β]
variable {P : ℝ → R3 → Prop} {O : β → R3 → R3}
variable {X Y : R3} {p u v K δ : ℝ}


noncomputable abbrev f := Frame.euclidean

def Before (X Y : R3) :=
  inner ℝ X f.N ≤ inner ℝ Y f.N ∧ (inner ℝ X f.N = inner ℝ Y f.N →
    inner ℝ X f.T ≤ inner ℝ Y f.T ∧ (inner ℝ X f.T = inner ℝ Y f.T →
      inner ℝ X f.e ≤ inner ℝ Y f.e))

def First (S : Set R3) (X : R3) := X ∈ S ∧ ∀ Y ∈ S, Before X Y

theorem First.unique {S : Set R3} (v : First S X) (w : First S Y) : X = Y := by
  obtain ⟨le,t⟩ := v.2 Y w.1
  obtain ⟨ge,s⟩ := w.2 X v.1
  have n := le_antisymm le ge
  obtain ⟨le,r⟩ := t n
  obtain ⟨ge,g⟩ := s n.symm
  have b := le_antisymm le ge
  have c := le_antisymm (r b) (g b.symm)
  conv_lhs => rw [f.split X,n,b,c]
  exact (f.split Y).symm

theorem first_exists {S : Set R3} (comp : IsCompact S) (ne : S.Nonempty) :
    ∃ X, First S X := by
  have cont (d : R3) : Continuous fun X => inner ℝ X d := by fun_prop
  obtain ⟨U,hu,h⟩ := comp.exists_isMinOn ne (cont f.N).continuousOn
  let T := S ∩ {X : R3 | inner ℝ X f.N = inner ℝ U f.N}
  have c : IsCompact T := comp.inter_right (isClosed_eq (cont _) continuous_const)
  obtain ⟨V,hv,g⟩ := c.exists_isMinOn ⟨U,hu,rfl⟩ (cont f.T).continuousOn
  let R := T ∩ {X : R3 | inner ℝ X f.T = inner ℝ V f.T}
  have r : IsCompact R := c.inter_right (isClosed_eq (cont _) continuous_const)
  obtain ⟨X,hx,m⟩ := r.exists_isMinOn ⟨V,hv,rfl⟩ (cont f.e).continuousOn
  have n : inner ℝ X f.N = inner ℝ U f.N := hx.1.2
  have t : inner ℝ X f.T = inner ℝ V f.T := hx.2
  refine ⟨X,hx.1.1,fun Y hy => ⟨n.trans_le (h hy),fun e => ?_⟩⟩
  have ty : Y ∈ T := ⟨hy,e.symm.trans n⟩
  exact ⟨t.trans_le (g ty),fun d => m (show Y ∈ R from ⟨ty,d.symm.trans t⟩)⟩

theorem before_formula {D : Tower W} {X Y : A → W → R3}
    (h : (D.ctx A).vector X) (g : (D.ctx A).vector Y) :
    (D.ctx A).formula (fun a w => Before (X a w) (Y a w)) :=
  ((h (fun _ => f.N)).le (g (fun _ => f.N))).and
    (((h (fun _ => f.N)).eq (g (fun _ => f.N))).imp
      (((h (fun _ => f.T)).le (g (fun _ => f.T))).and
        (((h (fun _ => f.T)).eq (g (fun _ => f.T))).imp
          ((h (fun _ => f.e)).le (g (fun _ => f.e))))))

theorem approx {S : Set R3} (h : X ∈ closure S) (c : ∀ i, Continuous (O i)) (pos : 0 < δ) :
    ∃ Y ∈ S, ∀ i, ‖O i X - O i Y‖ ≤ δ := by
  let g (X : R3) (i : β) := O i X
  have m : g X ∈ closure (g '' S) :=
    image_closure_subset_closure_image (continuous_pi c) ⟨X,h,rfl⟩
  obtain ⟨_,⟨Y,hy,rfl⟩,d⟩ := Metric.mem_closure_iff.mp m δ pos
  exact ⟨Y,hy,fun i => by simpa [g,dist_eq_norm] using ((dist_pi_lt_iff pos).mp d i).le⟩

end Forward


end Voronoi.Rate
