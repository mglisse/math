import Voronoi.OpenRays.Walk

/-!
# Heights at every observation separately
-/

namespace Voronoi.OpenRays

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies PlaneCopies Compression Towers LocalLists StationWalks ContactOrder OppositeRays RaySteps TiltedLevel CenterSlice
open scoped Classical
noncomputable section

variable {d n m b h L J k : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F H W : Finset Z} {V : Bool → Z → β} {e x y z v : Z}
variable {a a' o : Bool} {K G D A c η : ℝ} {i j : Fin n}
variable {T : Table S Z n} {U N O P Q B : R3} {t : Fin b ↪o Fin n} {σ : Bool → Bool}
variable {f : Frame R3} {I I' : Finset S.label} {l l' : S.label}
variable {ε c₀ : ℝ} {w : Fin n → Z → Bool → ℝ}
variable {C δ : ℝ} {Y : Z → R3} {W₀ : R3}
variable {r s : Fin (S.k+2)}

open BeamRows

variable {x y : ℝ} {X : R3}

theorem close (p : Approx f.e (P-O) x (1/10000)) :
    x/2 < along f O P ∧ along f O P ≤ 2*x ∧ ‖P-O‖ < 2*along f O P ∧
      256*|up f O P| < along f O P := by
  have a := p.aligned f.norme
  have z := norm_le_norm_sub_add (P-O) (x • f.e)
  rw [norm_smul,f.norme,Real.norm_of_nonneg p.pos.le] at z
  have c := (le_abs_self _).trans (along_bound f O P)
  have v := p.dot f.N
  rw [f.eN,mul_zero,sub_zero,f.normN,mul_one] at v
  unfold along up at *
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [a,z,c,p.pos,p.near,v]

theorem view (l : Approx f.e (P-O) x (1/10000))
    (r : Approx (-f.e) (Q-O) y (1/10000))
    (m : inner ℝ P f.N+δ/4 ≤ inner ℝ X f.N)
    (u : 16*x ≤ δ) (v : 16*y ≤ δ) :
    Beam f O X P ∧ Beam (turn f) O X Q ∧
    larger f O P Q ≤ 2*max x y ∧ min x y/2 < smaller f O P Q := by
  obtain ⟨a,b,c,h⟩ := close l
  obtain ⟨g,i,d,j⟩ := close (f:=turn f) r
  have n := (neg_le_abs _).trans (show |up f O P| ≤ x/128 by linarith only [h,b])
  have t : δ/4-x/128 ≤ up f O X := by
    unfold up at *
    rw [inner_sub_left] at n ⊢
    linarith only [n,m]
  refine ⟨⟨by linarith only [l.pos,a],c,h,?_⟩,⟨by linarith only [r.pos,g],d,j,?_⟩,
    max_le (by linarith only [b,le_max_left x y]) (by linarith only [i,le_max_right x y]),
    lt_min (by linarith only [a,min_le_left x y]) (by linarith only [g,min_le_right x y])⟩
  · linarith only [t,u,b,l.pos]
  change along (turn f) O Q < up f O X
  linarith only [t,v,u,i,r.pos]

end
end Voronoi.OpenRays
