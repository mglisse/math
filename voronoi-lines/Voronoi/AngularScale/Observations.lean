import Voronoi.AngularScale.Extract

/-!
# A long sequence of observations gives a good step for any seven labels
-/

namespace Voronoi.AngularScale

open Finset Exponent Exponent.Count Exponent.Nearest Angular AngularCount
open scoped Classical
noncomputable section

variable {E α : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {m n q B : ℕ} {a b c d i j h l y z : α} {F G : α → α → Prop}
variable {V : Finset α} {left : α → Prop} {L : α → Site E} {f : Frame E}
variable {ε K θ r x t : ℝ} {H X w : α → α → ℝ} {T : Fin m → ℝ}

open Polar

variable {S : Sample E} {r' s' : Fin (S.k+2)} {A C : Fin B → ℝ}
variable {D : S.label → S.label → Prop} {U : S.label → Site E}

theorem observations [Nonempty S.label] (p : Parameters E 1) (I : Intervals p A C)
    (roles : RoleGraph S D r' s') (same : ∀ i, (S.L i).Same (U i))
    (front : ∀ i, 0 ≤ inner ℝ (U i).u f.e)
    (z : Fin B) (t : Fin m ↪o Fin B) (earlier : ∀ k, z < t k)
    (first : ∀ ⦃x y⦄, D x y → Observation S f p (A z) (C z) x y)
    (hit : ∀ k, ∀ ⦃x y⦄, D x y → Observation S f p (A (t k)) (C (t k)) x y)
    (ord : ∀ k, ∀ ⦃x y⦄, D x y →
      statistic f U (4*(A (t k)/2)) x ≤ statistic f U (4*(A (t k)/2)) y) :
    Run D f U p.ε p.K (fun k => 4*(A (t k)/2)) p.d.count := by
  have sm (k) ⦃i⦄ (hi : live D i) : Small f (U i) p.ε (4*(A (t k)/2)) := by
    obtain ⟨j,e|e⟩ := hi
    · exact two_observations I (earlier k) (first e) (hit k e) (same i) (front i)
    · exact two_observations I (earlier k) (first e).symm (hit k e).symm (same i) (front i)
  refine ⟨fun k => by linarith only [I.pos (t k)],
    fun k => by linarith only [I.small (t k),p.small],?_,sm,ord,?_⟩
  · intro j k l
    rcases l.eq_or_lt with rfl|u
    · exact le_rfl
    dsimp
    linarith only [I.sep (t.strictMono u),I.valid (t j),I.pos (t j),
      mul_le_mul_of_nonneg_right p.large (I.positive (t j)).le]
  · intro s V small
    let W := V.filter (live D)
    have size : W.card ≤ 9*1+6 := (card_filter_le _ _).trans (small.trans (by decide))
    let left := fun i => S.color i = r'
    have forward ⦃x y⦄ (e : edge (either D) left W x y) : D x y :=
      roles.direct e.2.2.1 e.2.2.2
    have spans := I.spans (s.trans t)
    have choice := spans.chosen (f:=f) p.d size le_rfl U p.tune.pos
      (fun k _ _ e => ord (s k) (forward e)) (fun k _ u => sm (s k) (mem_filter.mp u).2)
      (fun k _ _ e => (hit (s k) (forward e)).point same fun _ hi =>
        roles.roles (forward e) (mem_filter.mp hi).2)
    obtain ⟨k,ok⟩ := choice
    have inj := ok.injective p.tune.pos p.tiny
      (fun _ _ ne => S.skew.different ne (same _) (same _))
    refine ⟨k,extract p.tune ok roles.simple inj ?_⟩
    rintro i j ⟨e,mi,mj⟩
    exact ⟨mem_filter.mpr ⟨mi,fst e⟩,mem_filter.mpr ⟨mj,snd e⟩,.inl e,(roles.color e).1⟩

end
end Voronoi.AngularScale
