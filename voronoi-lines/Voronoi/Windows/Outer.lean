import Voronoi.Windows.Ends

/-!
# Using the normal order inside each pressure range
-/

namespace Voronoi.Windows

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
open Paths

variable {h W₀ : Finset S.label → ℝ} {x' y' : S.label}
variable {F₀ : Finset (Finset S.label)}
variable {r : Finset S.label → ℕ}

variable {y₀ y₁ : Finset S.label → Finset S.label}
open Plateaus (Step Cross Axes)
def AtRoots (P : Angles χ) (c ε η J : ℝ) (n : ℕ) (S : Sample R3 χ) :=
  ∃ a t h w, ∃ tag : Keys S n, ∃ axis, Cross S c ε η J a t h w tag axis ∧
    (∀ i ∈ S.M, 0 < h i) ∧ (∀ i ∈ S.M, ∀ j ∈ S.M, h i = h j → w i = w j) ∧
    ∀ i ∈ S.M, ∀ I (b : I ⊆ S.M), (∀ j ∈ I, h j = h i) →
      ∃ T U, Travel.Range (P.atQ (levels S.n)) (S.within I b) T (w i) U

theorem atRoots (V : Motion χ) (P : Angles χ) (p : Setup c ε η J)
    (low : 100*c ≤ (P.atQ 0).δ) (n : ℕ) : Guard.Bound (χ:=χ) (AtRoots P c ε η J n) := by
  obtain ⟨m,f,s,d⟩ := Scales.run P p.pos low ε η J n
  obtain ⟨M,u⟩ := spacing 2 p.pe
  obtain ⟨l,b,g,sl,travel⟩ := Travel.schedule V P
  refine Ribbon.spatial_radius R3 V (a:=steps V (m+1)) (b:=b) (m:=l) (R:=M)
    (price_slow V s) sl ?_
  rintro S ⟨a,t,h,w,tag,axis,v,positive,same,leaf⟩
  have gauge : Gauge S id w :=
    ⟨fun _ h => v.pos h,(ordinary S).expand,(ordinary S).along,
      fun _ h _ x _ y => ((ordinary S).spread _ h _ x _ y).trans (v.below _ h)⟩
  refine ⟨id,w,⟨gauge,?_,fun _ _ _ _ _ _ _ _ => represents trivial⟩,?_⟩
  · intro i _ x _ I sub fit A
    refine ((v.shift (S.Q i x)).sub sub).blocks V _ d u ?_ A ?_
    · intro j hj y hy
      change ‖(S.inUnits (S.Q i x) one_pos).Q j y‖ ≤ _
      rw [Bundle.translated_foot,← dist_eq_norm]
      exact fit _ hj _ hy
    intro r r' e i mi j mj
    have d := sub (A.sub _ mi)
    have f := sub (A.sub _ mj)
    have g : w i < w j := by
      have z := v.pos d
      linarith only [A.gaps e _ mi _ mj,mul_le_mul_of_nonneg_right u.high z.le,z]
    exact (v.mono d f g.le).lt_of_ne (fun eq => g.ne (same _ d _ f eq))
  intro I sub O band fit
  rcases I.eq_empty_or_nonempty with rfl|⟨i,mi⟩
  · exact ⟨fun _ => 0,fun _ e => (notMem_empty _ e).elim,
      fun _ l ne => (ne.mono l).ne_empty rfl |>.elim⟩
  obtain ⟨H,_,eq⟩ := v.constant positive sub band
  have all (j) (mj : j ∈ I) := (eq _ mj).trans (eq _ mi).symm
  obtain ⟨T,U,r⟩ := leaf i (sub mi) I sub all
  refine Travel.Range.cover P (S.within I sub) r travel (O:=O) ?_
  intro j mj x hx
  rw [← same _ (sub mj) _ (sub mi) (all _ mj)]
  exact fit _ mj _ hx

end
end Voronoi.Windows
