import Voronoi.Exposure.Bearing
import Voronoi.AngularScale.Observations

/-!
# Angular layers after discarding failed observations
-/

namespace Voronoi.Exposure

open Finset Exponent Exponent.Nearest Set Filter
open scoped Classical Topology
noncomputable section

variable {α : Type} {L B : α → Site R3} {S T U V : Finset α}
variable {i j k l : α} {x y z p v w e : R3} {t r s : ℝ} {a b d m n G : ℕ}

open Polar Count Angular AngularScale AngularCount

variable {S : Sample R3 (some d)} {W T U V : Finset S.label} {i j k l : S.label}
variable {Y : Layout S} {h : S.Hit W i j}
variable {f : Frame R3} {p : Parameters R3 1} {A C : Fin b → ℝ}
variable {r' s' : Fin (S.k+2)} {F : S.label → S.label → Prop}
variable {D : S.label → Site R3} {safe : Safety S}

theorem distinct_steps (I : Intervals p A C) {t u : Fin b} {x : ℝ}
    (a : x ∈ Icc (A t) (C t)) (c : x ∈ Icc (A u) (C u)) : t = u := by
  have cmp (i j : Fin b) (v : x ∈ Icc (A i) (C i)) (w : x ∈ Icc (A j) (C j)) :
      ¬ i < j := by
    intro e
    linarith only [v.2,w.1,I.sep e,mul_le_mul_of_nonneg_right p.large
      (I.positive i).le,I.positive i]
  exact le_antisymm (not_lt.mp (cmp u t c a)) (not_lt.mp (cmp t u a c))

theorem observations [Nonempty S.label] (p : Parameters R3 1) (I : Intervals p A C)
    (good : Good Y safe)
    (roles : RoleGraph S F r' s') (same : ∀ i, (Y.1 i).Same (D i))
    (front : ∀ i, 0 ≤ inner ℝ (D i).u f.e)
    (z : Fin b) (t : Fin m ↪o Fin b) (earlier : ∀ k, z < t k)
    (first : ∀ ⦃x y⦄, F x y → Tracked Y f p (A z) (C z) x y)
    (hit : ∀ k, ∀ ⦃x y⦄, F x y → Tracked Y f p (A (t k)) (C (t k)) x y)
    (ord : ∀ k, ∀ ⦃x y⦄, F x y →
      statistic f D (4*(A (t k)/2)) x ≤ statistic f D (4*(A (t k)/2)) y) :
    Run F f D p.ε p.K (fun k => 4*(A (t k)/2)) (p.d.count + loss d 7) := by
  have sm (k) ⦃i⦄ (hi : live F i) : Small f (D i) p.ε (4*(A (t k)/2)) := by
    obtain ⟨j,e|e⟩ := hi
    · obtain ⟨_,_,_,a⟩ := first e
      obtain ⟨_,_,_,c⟩ := hit k e
      exact Window.close I (earlier k) (a ∅) (c ∅) (same i) (front i)
    · obtain ⟨_,_,_,a⟩ := first e
      obtain ⟨_,_,_,c⟩ := hit k e
      exact Window.close I (earlier k) (flip_window (a ∅)) (flip_window (c ∅))
        (same i) (front i)
  refine ⟨fun k => by linarith only [I.pos (t k)],
    fun k => by linarith only [I.small (t k),p.small],?_,sm,ord,?_⟩
  · intro j k l
    rcases l.eq_or_lt with rfl|u
    · exact le_rfl
    dsimp
    linarith only [I.sep (t.strictMono u),I.valid (t j),I.pos (t j),
      mul_le_mul_of_nonneg_right p.large (I.positive (t j)).le]
  · intro s V small
    let W := V.filter (live F)
    have cap : W.card ≤ 7 := (card_filter_le _ _).trans small
    have size : W.card ≤ 9*1+6 := cap.trans (by decide)
    let left := fun i => S.color i = r'
    have forward ⦃x y⦄ (e : edge (either F) left W x y) : F x y :=
      roles.direct e.2.2.1 e.2.2.2
    let B (i : Fin (p.d.count + loss d 7)) (w : Finset S.label) :=
      β S f.N w ∈ Icc (A (t (s i))) (C (t (s i)))
    have apart : ∀ ⦃i j w⦄, B i w → B j w → i = j :=
      fun _ _ _ a c => s.injective (t.injective (distinct_steps I a c))
    obtain ⟨u,kept⟩ := suborder (clear apart cap) (m:=p.d.count) le_rfl
    have spans := I.spans ((u.trans s).trans t)
    have choice := spans.chosen (f:=f) p.d size le_rfl D p.tune.pos
      (fun k _ _ e => ord (s (u k)) (forward e))
      (fun k _ l => sm (s (u k)) (mem_filter.mp l).2)
      (by
        intro k x y e
        obtain ⟨w,h,v,g⟩ := hit (s (u k)) (forward e)
        have a := kept k w v _ _ h e.1 e.2.1 (fun _ m =>
          roles.roles (forward e) (mem_filter.mp m).2)
        exact (g W).point same (good.pair a).tie (good.pair a).strict)
    obtain ⟨k,ok⟩ := choice
    have inj := ok.injective p.tune.pos p.tiny
      (fun _ _ ne => good.skew.different ne (same _) (same _))
    refine ⟨u k,extract p.tune ok roles.simple inj ?_⟩
    rintro i j ⟨e,mi,mj⟩
    exact ⟨mem_filter.mpr ⟨mi,fst e⟩,mem_filter.mpr ⟨mj,snd e⟩,.inl e,(roles.color e).1⟩

end
end Voronoi.Exposure
