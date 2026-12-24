import Voronoi.Paths.Powers
import Voronoi.Scales.Caps

/-!
# Common caps without monotonicity of the aspect ratio
-/

namespace Voronoi.Paths

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v : S.label}
variable {N O Z X Y U V Q W : R3} {b d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {w : Finset S.label → ℝ}
variable {f : ℕ → ℕ}
variable {N₀ : ℕ}
variable {z z' : S.label}
open Breadth
variable {t a : Finset S.label → ℝ}
variable {m l₀' : ℕ}
variable {tag : Keys S n} {axis : Fin n → R3}
variable {C₀ : Finset (Finset S.label × S.label)} {p₀ p₁ p₂ : Finset S.label × S.label}
variable {root : Finset S.label → Finset S.label}
variable {x' y' : S.label}

structure Thin (S : Sample R3 χ) (K c : ℝ) (a t : Finset S.label → ℝ) : Prop
    extends Measurements S a t where
  grow : Growth S K a t
  small : ∀ i ∈ S.M, 64*a i ≤ c

def Directed (K c : ℝ) (S : Sample R3 χ) :=
  ∃ a t, Thin S K c a t ∧ Aligned S c ∧ Near S a

theorem directed (V : Motion χ) (P : Angles χ) (p : Setup c ε η J)
    (h : 100*c ≤ (P.atQ 0).δ) (l : 128000000*c ≤ 1) (pk : 2 ≤ K) (small : K*c ≤ 1) :
    Guard.Bound (χ:=χ) (Directed K c) := by
  refine by_normals p (growing V P p h pk small l) ?_ ?_
  · rintro S ⟨a,t,m,_⟩ i mi
    linarith only [m.toMeasurements.short mi,
      mul_le_mul_of_nonneg_right (m.small _ mi) (S.positive_r _ mi).le,
      mul_pos (m.pa _ mi) (S.positive_r _ mi)]
  rintro S ⟨a,t,m,d,v⟩ I sub cap bands
  exact ⟨a,t,⟨m.toMeasurements.sub sub,fun _ h => m.small _ (sub h),
    fun _ h _ x _ j => d _ (sub h) _ x _ (sub j),fun _ h => v _ (sub h),cap,bands⟩,m.grow.sub sub⟩

/-- Orient by a small cap, keeping the local aspect estimate and the
center of the cap available to subsequent arguments. -/
theorem direction_cost (pc : 0 < c) (small : c ≤ 1) :
    ∃ K : ℕ, ∀ {Q R : Sample R3 χ → Prop} {f : ℕ → ℕ} (_ : Guard.Pays R f)
    (_ : ∀ (S : Sample R3 χ), Q S →
      ∃ a t, Measurements S a t ∧ (∀ i ∈ S.M, 64*a i ≤ c) ∧
        ∀ I (h : I ⊆ S.M) N, ‖N‖ = 1 →
          (∀ j ∈ I, ∀ x ∈ j, ‖((S.L x).face N).u-N‖ ≤ c/2) →
          Aligned (Bundle.orient (S.within I h) N) c →
          Near (Bundle.orient (S.within I h) N) a → R (Bundle.orient (S.within I h) N)), Guard.Pays Q (fun l => K * f l) := by
  obtain ⟨n,r,f⟩ := mesh R3 1 (by positivity : 0 < c/4)
  refine ⟨n,?_⟩
  intro Q R g cost plan
  have facing : Guard.Pays (χ:=χ) (fun S => ∃ N, R (Bundle.orient S N)) g :=
    fun S ⟨N,l⟩ => cost (Bundle.orient S N) l
  refine facing.layers (fun _ => n) ?_
  intro S s
  obtain ⟨a,t,h,u,w⟩ := plan S s
  choose! V norm near using fun i m => h.direction (i:=i) m
  let k := r ∘ V
  refine ⟨Fin n,k,(card_le_univ _).trans (by simp),?_⟩
  intro i mi
  have sub : (S.piece k i).M ⊆ S.M := fun _ h => (mem_fiber.mp h).1
  let L := fun x => ((S.L x).face (V i)).u
  have close (j) (m : j ∈ (S.piece k i).M) : dist (V j) (V i) ≤ c/4 := by
    rw [dist_eq_norm]
    exact (f _ _ (norm _ (sub m)).le (norm _ mi).le (mem_fiber.mp m).2).le
  have z (j) (m : j ∈ (S.piece k i).M) (x) (l : x ∈ j) :
      ‖L x-V j‖ ≤ 3*a j ∧ ‖L x-V i‖ ≤ c/2 := by
    have d := near _ (sub m) _ l
    have w : Bundle.gap (S.L x).u (V j) ≤ c/4 := by
      linarith only [d,u _ (sub m),pc]
    have eq := Scales.oriented (S.L x) (norm _ mi) (norm _ (sub m)) small (close _ m) w
    refine ⟨eq.trans_le d,?_⟩
    unfold L
    rw [Bundle.face_gap _ (norm _ mi)]
    linarith only [Bundle.gap_triangle (S.L x).u (V j) (V i),w,close _ m]
  refine ⟨V i,w _ sub (V i) (norm _ mi) (fun _ m _ b => (z _ m _ b).2) ?_ ?_⟩
  · intro j m x hx k n y hy
    change ‖L x-L y‖ ≤ c
    have b := norm_sub_le_norm_sub_add_norm_sub (L x) (V i) (L y)
    rw [norm_sub_rev (V i)] at b
    linarith only [b,(z _ m _ hx).2,(z _ n _ hy).2]
  intro j m x hx y hy
  change ‖L x-L y‖ ≤ 8*a j
  have b := norm_sub_le_norm_sub_add_norm_sub (L x) (V j) (L y)
  rw [norm_sub_rev (V j)] at b
  linarith only [b,(z _ m _ hx).1,(z _ m _ hy).1,h.pa _ (sub m)]

theorem by_direction {Λ : (ℕ → ℕ) → Prop} [Short.Costs Λ] {Q R : Sample R3 χ → Prop} (cost : Guard.Bound (χ:=χ) R Λ)
    (pc : 0 < c) (small : c ≤ 1) (plan : ∀ (S : Sample R3 χ), Q S →
      ∃ a t, Measurements S a t ∧ (∀ i ∈ S.M, 64*a i ≤ c) ∧
        ∀ I (h : I ⊆ S.M) N, ‖N‖ = 1 →
          (∀ j ∈ I, ∀ x ∈ j, ‖((S.L x).face N).u-N‖ ≤ c/2) →
          Aligned (Bundle.orient (S.within I h) N) c →
          Near (Bundle.orient (S.within I h) N) a → R (Bundle.orient (S.within I h) N)) :
    Guard.Bound (χ:=χ) Q Λ := by
  obtain ⟨K,r⟩ := direction_cost (χ:=χ) pc small
  obtain ⟨f,s,h⟩ := cost
  exact ⟨_,Short.Costs.mul (Short.Costs.constant K) s,r (f:=f) h plan⟩

theorem thin (cost : Guard.Bound (χ:=χ) (Directed K c)) (pc : 0 < c) (small : c ≤ 1) :
    Guard.Bound (χ:=χ) (fun S => ∃ a t, Thin S K c a t) := by
  refine by_direction cost pc small ?_
  rintro S ⟨a,t,h⟩
  refine ⟨a,t,h.toMeasurements,h.small,?_⟩
  intro I sub N _ _ d v
  exact ⟨a,t,⟨(h.toMeasurements.sub sub).face N,⟨(h.grow.sub sub).width,(h.grow.sub sub).time⟩,
    fun _ m => h.small _ (sub m)⟩,d,v⟩

end
end Voronoi.Paths
