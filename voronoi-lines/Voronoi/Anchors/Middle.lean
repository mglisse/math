import Voronoi.Anchors.Fall

/-!
# The angle test outside the narrow central region
-/

namespace Voronoi.Anchors

open Finset Exponent Exponent.Count Nearest Budget Orders Short Polar
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j : Finset S.label} {x y : S.label}
variable {k m b n D r q l : ℕ} {K R H c C δ M ε s η : ℝ} {N : R3}
variable {L B : ℝ} {a : Finset S.label → ℝ}

variable [Geometry χ]

theorem stretch (V : Motion χ) (P : Angles χ) (big : 201 ≤ C) (ht : 8*C ≤ H)
    (cap : 2*C ≤ (P.atQ 0).δ*H) (pc : 0 < c) (low : c ≤ 1/100)
    (pe : 0 < η) (K : ℝ) : Pass (χ:=χ) (Stretch c C H η K) := by
  obtain ⟨B,n,f,slow,sep⟩ := away_test V P big (by linarith only [big,ht]) cap pc low
  obtain ⟨R,b,l,g⟩ := Geometry.tall (χ:=χ) (2*C)
  let Q (N : R3) (S : Sample R3 χ) := Stretch c C H η K N S ∧
    ∀ i ∈ S.M, ∀ j ∈ S.M, ‖S.T N j - S.T N i‖ ≤ η
  have r : Pass Q := by
    refine Pass.ordered false B K K (2*C*R/c) n b slow (Slow.const l) ?_
    rintro N S ⟨w,z⟩
    refine ⟨S.d,S.positive_d,fun i hi j hj => w.bounded i hi j hj (z i hi j hj),
      fun q => sep q S ⟨w.sm,N,w.axis,w.away⟩,?_⟩
    rintro q U h ⟨r,p,band⟩ A
    have d := w.sub h
    obtain ⟨D,s⟩ := reverse_series pc big d.away d.axis p band A
    exact (g (Tall.normalize_at big ht d.sm d.axis p band) D q).mono fun _ _ e => s e
  obtain ⟨m,code,step⟩ := Exponent.mesh R3 1 pe
  refine r.partition (Fin m) ?_
  intro N S w
  refine ⟨code ∘ S.T N,?_⟩
  intro i _
  have sub : (S.piece (code ∘ S.T N) i).M ⊆ S.M := fun _ h => (mem_fiber.mp h).1
  refine ⟨w.sub sub,?_⟩
  intro j hj l hl
  exact (step _ _ (w.away.unit pc (sub hl)).le (w.away.unit pc (sub hj)).le
    ((mem_fiber.mp hl).2.trans (mem_fiber.mp hj).2.symm)).le

/-- All marks where the small-contact test could fail already have
a useful returning line. -/
theorem middle (V : Motion χ) (P : Angles χ) (big : 201 ≤ C) (ht : 8*C ≤ H)
    (cap : 2*C ≤ (P.atQ 0).δ*H) (low : c ≤ 1/100)
    (cost : 2*(2/(P.atQ 0).δ)+2 ≤ C) (p : Margin (P.atQ 0).δ c ε η K) :
    Pass (χ:=χ) (fun N S => Scene (P.atQ 0).δ ε H N S ∧ Away S N c) := by
  let δ := (P.atQ 0).δ
  refine (angular P K ε H).divide (stretch V P big ht cap p.pc low p.pos K) ?_
  rintro N S ⟨d,a⟩
  let f (i) := decide (Early δ K N S i)
  refine ⟨f,?_⟩
  intro i _
  have sub : (S.piece f i).M ⊆ S.M := fun _ h => (mem_fiber.mp h).1
  have eq (j) (hj : j ∈ (S.piece f i).M) : f j = f i := (mem_fiber.mp hj).2
  by_cases e : Early δ K N S i
  · exact .inl ⟨d.sub sub,fun j hj => Early.sub
      (of_decide_eq_true ((eq _ hj).trans (decide_eq_true e))) sub⟩
  have bound (j) (hj : j ∈ (S.piece f i).M) :=
    large_contact p d a (sub hj) (of_decide_eq_false ((eq _ hj).trans (decide_eq_false e)))
  refine .inr ⟨d.diam.sub sub,(d.sub sub).axis (div_nonneg (by norm_num) p.pd.le) cost
    (fun j hj => (bound _ hj).2),a.sub sub,?_⟩
  intro j hj l hl
  exact barrier (S:=S) p d a (sub hj) (sub hl) (bound _ hj).1

end
end Voronoi.Anchors
