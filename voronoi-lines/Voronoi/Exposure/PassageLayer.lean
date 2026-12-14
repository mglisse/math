import Voronoi.Exposure.PassageGate

/-!
# Building the layers using only observations on the tested labels
-/

namespace Voronoi.Exposure

open Finset Set Filter Exponent Exponent.Nearest Exponent.LiftedSlice Exponent.Count
open scoped Classical Topology
noncomputable section

namespace Flow

variable {α : Type} {d q b n m k h : ℕ} {S : Sample R3 (some d)}
variable {W V T : Finset S.label} {i j a c : S.label} {Y : Layout S} {X U : R3}
variable {s : S.label → Bool} {F : S.label → S.label → Prop} {r r' : Fin (S.k+2)}
variable {G : Log.Gate R3} {M : Log.Wall R3} {l u p z : ℝ} {L H : Fin b → ℝ}

open Log

variable {v w : α → S.label} {D : Finset α} {x : Fin b → α → Finset S.label}
variable {t : Fin b}

def layer (g : Good Y (safe S G s L H))
    (inj : Function.Injective (fun e => (v e,w e)))
    (obs : ∀ t e, Ready S G s (v e) (w e) (x t e) (L t) (H t))
    (t : Fin b) : Layer v w R3 where
  G := G
  A := Y.1
  s := s
  L := L t
  H := H t
  sk := g.skew
  simple := inj
  allowed e f p := ∃ V, Log.labels v w {e,f} ⊆ V ∧ Available S (x t e) (v e) (w e) V ∧
    Y.2 (x t e,v e,w e,V) = p
  link := by
    rintro e f _ _ ⟨V,l,a,rfl⟩ ⟨T,r,c,rfl⟩ _ _
    refine (g.joins _ _ _ _ _ a c).mono ?_
    rintro X ⟨b,h⟩
    have m : e ∈ ({e,f} : Finset α) := by simp
    have d := Space.step (h t (obs t e)) b (Finset.subset_inter l r)
      (labels_v m) (labels_w m) (obs t e).1.ne
    exact ⟨d.visit,d.level⟩

theorem sublist {P : Fin b → Prop} (p : Reach.Usually k P)
    (U : Finset (Fin b)) (many : k+m < U.card) :
    ∃ B, B ⊆ U ∧ m < B.card ∧ ∀ t ∈ B, P t := by
  refine ⟨U.filter P,filter_subset _ _,?_,fun _ h => (mem_filter.mp h).2⟩
  have f : (U.filter fun t => ¬P t).card ≤ k :=
    (Finset.card_le_card (filter_subset_filter (fun t => ¬P t) (subset_univ _))).trans p
  have c := card_filter_add_card_filter_not (s:=U) P
  omega

theorem on_labels (colors : ∀ e, S.color (v e) = r ∧ S.color (w e) = r')
    {e : α} (m : e ∈ D) (p : Pass S s (v e) (w e) W (L t) (H t))
    (ready : Works S (Log.labels v w D) L H t) :
    Available S W (v e) (w e) (Log.labels v w D) := by
  refine ready (v e) (labels_v m) W p.first.2.2 _ _ p.hit (labels_v m) (labels_w m) ?_
  intro a ha
  letI : DecidableEq S.label := Classical.typeDecidableEq _
  rcases mem_union.mp ha with h|h
  · obtain ⟨f,_,rfl⟩ := mem_image.mp h
    exact .inl ((colors f).1.trans (colors e).1.symm)
  · obtain ⟨f,_,rfl⟩ := mem_image.mp h
    exact .inr ((colors f).2.trans (colors e).2.symm)

def cost (d m : ℕ) := failures d 8 + Log.loss m

theorem steps (g : Good Y (safe S G s L H)) (codes : Gate.Codes R3 m)
    (inj : Function.Injective (fun e => (v e,w e)))
    (colors : ∀ e, S.color (v e) = r ∧ S.color (w e) = r')
    (ord : ∀ ⦃t u⦄, t < u → H t < L u)
    (obs : ∀ t e, Ready S G s (v e) (w e) (x t e) (L t) (H t))
    (small : D.card ≤ 4) (U : Finset (Fin b)) (many : cost d m < U.card) :
    ∃ t ∈ U, ∀ e ∈ D, Nonempty ((layer g inj obs t).Moves D e) := by
  let V := Log.labels v w D
  have sz : V.card ≤ 8 := Log.labels_le.trans (by omega)
  obtain ⟨B,sub,big,ok⟩ := sublist (good_steps sz ord) U many
  have available (t) (ht : t ∈ B) (e) (he : e ∈ D) :=
    on_labels (W:=x t e) (s:=s) colors he
      ⟨(obs t e).1,(obs t e).2.first,(obs t e).2.second⟩ (ok t ht)
  let Z := fun t e => Y.2 (x t e,v e,w e,V)
  have passes (t) (ht : t ∈ B) (e) (he : e ∈ D) :
      Step G Y.1 V s (v e) (w e) (Z t e) (L t) (H t) := by
    have a := available t ht e he
    exact (g.keeps a t (obs t e)).step (g.pair a) (Finset.Subset.refl _)
      (labels_v he) (labels_w he) (obs t e).1.ne
  obtain ⟨t,mt,paths⟩ := Log.sublist codes ord passes small big
  refine ⟨t,sub mt,?_⟩
  intro e he
  obtain ⟨p⟩ := paths e he
  refine ⟨Z t e,?_,p⟩
  intro f hf
  exact ⟨V,labels_mono (insert_subset he (singleton_subset_iff.mpr hf)),available _ mt e he,rfl⟩

end Flow

end
end Voronoi.Exposure
