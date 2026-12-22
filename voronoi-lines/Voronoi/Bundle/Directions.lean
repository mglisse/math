import Voronoi.Bundle.Stretch
import Voronoi.Exponent.Orient

/-!
# An unoriented angle and a common orientation of the sample
-/

namespace Voronoi.Bundle

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v : S.label}
variable {N T X Y U V : R3} {a b d m r s c θ τ ε δ σ h A B C D E H K M R : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {f : ℕ → ℕ} {w : Finset S.label → ℝ}

def gap (U V : R3) := min (dist U V) (dist U (-V))

theorem gap_le : gap U V ≤ ‖U-V‖ := by
  rw [← dist_eq_norm]
  exact min_le_left _ _

theorem gap_nonneg (U V : R3) : 0 ≤ gap U V :=
  le_min dist_nonneg dist_nonneg

theorem gap_sq (u : ‖U‖ = 1) (v : ‖V‖ = 1) :
    gap U V ^ 2 = 2-2*|inner ℝ U V| := by
  have a : dist U V ^ 2 = 2-2*inner ℝ U V := by
    rw [dist_eq_norm,norm_sub_sq_real,u,v]; ring
  have b : dist U (-V) ^ 2 = 2+2*inner ℝ U V := by
    rw [dist_eq_norm,norm_sub_sq_real,u,norm_neg,v,inner_neg_right]; ring
  unfold gap
  rcases le_total 0 (inner ℝ U V) with p|p
  · rw [min_eq_left (le_of_sq_le_sq (by linarith only [a,b,p]) dist_nonneg),a,abs_of_nonneg p]
  rw [min_eq_right (le_of_sq_le_sq (by linarith only [a,b,p]) dist_nonneg),b,abs_of_nonpos p]
  ring

theorem gap_change (u : ‖U‖ = 1) (v : ‖V‖ = 1) (x : ‖X‖ = 1) (y : ‖Y‖ = 1)
    (e : |inner ℝ U V| = |inner ℝ X Y|) : gap U V = gap X Y := by
  have s : gap U V ^ 2 = gap X Y ^ 2 := by rw [gap_sq u v,gap_sq x y,e]
  exact le_antisymm (le_of_sq_le_sq s.le (gap_nonneg _ _))
    (le_of_sq_le_sq s.ge (gap_nonneg _ _))

theorem face_gap (i : Site R3) (n : ‖N‖ = 1) : ‖(i.face N).u-N‖ = gap i.u N := by
  have e : ‖(i.face N).u-N‖^2 = gap i.u N ^ 2 := by
    rw [gap_sq i.unit n,← (i.face_same N).angle,abs_of_nonneg (i.face_pos N),
      norm_sub_sq_real,(i.face N).unit,n]
    ring
  exact le_antisymm (le_of_sq_le_sq e.le (gap_nonneg _ _)) (le_of_sq_le_sq e.ge (norm_nonneg _))

theorem gap_triangle (U V N : R3) : gap U N ≤ gap U V + dist V N := by
  rw [gap, gap, ← min_add_add_right]
  refine le_min ((min_le_left _ _).trans (dist_triangle U V N)) ?_
  have h := dist_triangle U (-V) (-N)
  rw [dist_neg_neg] at h
  exact (min_le_right _ _).trans h

theorem face_skew {α : Type} {L : α → Site R3} (p : Skew L) (N : R3) :
    Skew (fun x => (L x).face N) := by
  have t (i : Site R3) (s : ℝ) : ∃ a, (i.face N).atStation s = i.atStation a := by
    have e := i.face_same N
    rw [Site.atStation,e.1]
    rcases e.2 with z|z
    · exact ⟨s,by rw [z]; rfl⟩
    exact ⟨-s,by rw [z,smul_neg,Site.atStation,neg_smul]⟩
  constructor
  · intro x y d s a
    obtain ⟨s',hs⟩ := t (L x) s
    obtain ⟨a',ha⟩ := t (L y) a
    rw [hs,ha]
    exact p.disjoint _ _ d _ _
  intro x y d
  rw [← abs_lt,((L x).face_same N).angle,real_inner_comm,
    ((L y).face_same N).angle,real_inner_comm,abs_lt]
  exact p.angle _ _ d

theorem face_proper {α : Type} {L : α → Site R3} (p : ProperSites χ L) (N : R3) :
    ProperSites χ (fun x => (L x).face N) := by
  cases χ
  · exact face_skew p N
  intro i j ne X same
  rw [((L i).face_same N).angle,real_inner_comm,((L j).face_same N).angle,real_inner_comm]
  exact p i j ne X (((L i).face_same N).foot X |>.symm.trans (same.trans
    ((L j).face_same N |>.foot X)))

theorem face_leads {α : Type} {L : α → Site R3} {R : Finset α}
    (p : Leads χ L R X) (N : R3) : Leads χ (fun x => (L x).face N) R X := by
  cases χ
  · intro x
    rw [p x]
    exact forall_congr' (fun y => by rw [((L x).face_same N).score,((L y).face_same N).score])
  intro x hx y
  rw [((L x).face_same N).score,((L y).face_same N).score]
  exact p x hx y

theorem face_checks (S : Sample R3 χ) (N : R3) :
    Checks χ (fun x => (S.L x).face N) S.M S.X S.color := by
  cases χ with
  | none => trivial
  | some d =>
    have w : Recorded d S.L S.M S.X S.color := S.s.checks
    refine ⟨?_,w.once,?_⟩
    · intro I m x hx y hy n
      rw [((S.L x).face_same N).foot,((S.L y).face_same N).foot]
      exact w.separate _ m _ hx _ hy n
    intro V
    obtain ⟨Z,n,t⟩ := w.tests V
    refine ⟨Z,n,?_⟩
    intro I m outside x hx y hy ne b c r
    obtain ⟨v,u,f⟩ := t _ m outside _ hx _ hy ne b c r
    refine ⟨v,?_,?_⟩
    · rw [((S.L x).face_same N).foot,((S.L y).face_same N).foot]
      exact u
    intro z hz p q e
    rw [((S.L z).face_same N).score,((S.L x).face_same N).score] at e
    rw [((S.L z).face_same N).foot,((S.L x).face_same N).foot]
    exact f _ hz p q e

def orient (S : Sample R3 χ) (N : R3) : Sample R3 χ :=
  ⟨S.label,S.positive,fun x => (S.L x).face N,face_proper S.sites N,S.k,S.pk,S.small,S.M,
    ⟨S.X,S.r,S.d,S.color,S.s.size,by
      intro i hi
      have m := S.s.mark i hi
      have f (x : S.label) := ((S.L x).face_same N).foot (S.X i)
      refine ⟨face_leads m.wins N,m.pos,m.cap,?_,?_,?_⟩
      · intro x hx
        rw [Site.residual,f]
        exact m.radius x hx
      · intro x hx y hy
        rw [f,f]
        exact m.spread _ hx _ hy
      · obtain ⟨x,hx,y,hy,d⟩ := m.attained
        exact ⟨x,hx,y,hy,by rw [f,f]; exact d⟩,S.s.inj,face_checks S N⟩⟩

theorem orient_Q (N : R3) : (orient S N).Q i x = S.Q i x :=
  ((S.L x).face_same N).foot _

end
end Voronoi.Bundle
