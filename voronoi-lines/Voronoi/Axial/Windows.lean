import Voronoi.Axial.Formula
import Voronoi.Axial.Cuts
import Voronoi.Exponent.AngularCuts

/-!
# Common angular intervals for two selections
-/

namespace Voronoi.Axial

open Exponent
open scoped Classical
noncomputable section

open Set
variable {f : Frame R3} {i j k l a b c d : Site R3}
variable {u v w p q z X Y Z V : R3}
variable {U m n x y s t r R D H J K L M A B C α β γ ε η θ τ σ δ ρ : ℝ}
variable {F : Format} {n : ℕ} {l₀ z₀ : Fin n → ℝ}

namespace Format

def constant (F : Format) := max 100 (Monomials.factor (F.m:ℝ) F.m)

theorem big (F : Format) : 100 ≤ F.constant := le_max_left _ _

/-- Enough intervals for the two selection problems, the two
determinants, and every pair of direction and offset comparisons. -/
def count (F : Format) := (9*0+6)^2*(F.m+F.m+6+2)+1

theorem comparison (F : Format) {R : ℝ → ℝ} (P : Monomials.Piece R (F.m:ℝ) F.m x y)
    (pos : 0 < x) (wide : (F.m:ℝ)*F.m*x < y) (margin : 16*x ≤ y)
    (ht : t ∈ Icc (4*x/2) (2*(4*x))) :
    Monomials.Within F.constant (R t) (R (4*x)) := by
  obtain ⟨p,r,diff,mi,ni,sel⟩ := P.balance
  have w : Monomials.Within 4 t (4*x) :=
    ⟨by linarith only [pos,ht.1],by positivity,by linarith only [pos,ht.2],
      by linarith only [pos,ht.1]⟩
  have one : (1:ℝ) ≤ F.m := by exact_mod_cast F.one
  exact (Monomials.wide_interval pos wide one sel diff mi ni
    ⟨by linarith only [ht.1,pos],by linarith only [ht.2,margin,pos]⟩
    ⟨by linarith only [pos],by linarith only [margin,pos]⟩ w (by norm_num)).mono (le_max_right ..)

end Format

structure Windows (F : Format) (l₀ z₀ : Fin n → ℝ) : Prop
    extends Angular.Spans l₀ z₀ F.m where
  room : ∀ k, 80000*l₀ k ≤ z₀ k

namespace Windows
variable (I : Windows F l₀ z₀)
include I

theorem order : StrictMono l₀ := by
  intro i j ij
  linarith only [I.gap ij,I.pos i,I.room i]

theorem large (k : Fin n) : Icc (4*l₀ k/4) (4*(4*l₀ k)) ⊆ Icc (l₀ k) (z₀ k) :=
  Icc_subset_Icc (by linarith) (by linarith only [I.margin k])

theorem control {S : Finset ℝ} {k : Fin n} {P : ℝ → Prop}
    (free : ∀ t ∈ Icc (l₀ k) (z₀ k), t ∉ S)
    (test : ∀ t : ℝ, 0 < t → (∀ z ∈ Icc t (10000*t), z ∉ S) → P t) :
    ∀ t ∈ Icc (4*l₀ k/2) (2*(4*l₀ k)), P t := by
  intro t ht
  apply test t (by linarith only [I.pos k,ht.1])
  intro z hz
  exact free z ⟨by linarith only [I.pos k,ht.1,hz.1],by linarith only [I.room k,ht.2,hz.2]⟩

theorem choose (J : ℝ) (ph : 0 < η) (cap : η ≤ ε) (tiny : ε ≤ tol)
    (f : Frame R3) (a b c d : Site R3) :
    ∃ S : Finset ℝ, S.card ≤ F.m ∧ ∀ k : Fin n, (∀ t ∈ Icc (l₀ k) (z₀ k), t ∉ S) →
      (∃ t ∈ Icc (l₀ k) (z₀ k), ∃ r x, Hit f a b c d η ε t r x ∧ Limit J η ε t r x) →
      ∃ R W : ℝ → ℝ, Track f a b c d η ε (4*l₀ k) F.constant R W ∧
        ∀ t ∈ Icc (4*l₀ k/2) (2*(4*l₀ k)), Limit J η ε t (R t) (W t) := by
  obtain ⟨S,small,dec⟩ := F.decompose ⟨f,a,b,c,d,η,ε,J⟩
  refine ⟨S,small,?_⟩
  intro k free hit
  have pos := I.pos k
  have margin := I.margin k
  have inner : Icc (4*l₀ k/2) (2*(4*l₀ k)) ⊆ Icc (l₀ k) (z₀ k) :=
    Icc_subset_Icc (by linarith) (by linarith)
  obtain ⟨R,W,r,w,actual⟩ := dec _ _ pos free hit
  exact ⟨R,W,⟨by positivity,I.size k,ph,cap,tiny,r.cont.mono inner,w.mono inner,
    fun t ht => (actual t (inner ht)).1,fun _ ht =>
      F.comparison r pos (I.toSpans.wide _) margin ht⟩,fun t ht => (actual t (inner ht)).2⟩

end Windows

end
end Voronoi.Axial
