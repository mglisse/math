import Voronoi.Fan.Survivors

/-!
# A failing triple forces a nearby fourth contact
-/

namespace Voronoi.Fan

open Finset Exponent Exponent.Nearest Arbitrary Set Filter
open scoped Classical Topology
noncomputable section

variable {α : Type} {L B : α → Site R3} {S T U V : Finset α}
variable {i j k l : α} {x y z p v w e : R3} {t r s : ℝ} {a b d m n G : ℕ}

variable [Fintype α] {W : Set R3}

def Contact (B : α → Site R3) (U : Finset α) (W : Set R3) :=
  ∃ z ∈ W, U ⊂ winners B z

omit [Fintype α] in
theorem not_weak_near (h : ¬ Weak L U x) :
    ∀ᶠ p : (α → Site R3) × R3 in 𝓝 (L,x), ¬ Weak p.1 U p.2 := by
  unfold Weak at h
  push Not at h
  obtain ⟨i,m,j,l⟩ := h
  filter_upwards [((score_joint i).continuousAt (x:=(L,x))).eventually_lt
    (score_joint j).continuousAt l] with p g w
  exact g.not_ge (w i m j)

/-- Find a stable fourth contact after realizing the strict triple anywhere
sufficiently close to the original point. -/
theorem loss (h : Triple L U x) (q : ¬ Survives L U x) (hw : W ∈ 𝓝 x) :
    ∀ᶠ p : (α → Site R3) × R3 in 𝓝 (L,x), Exact p.1 U p.2 →
      ∀ᶠ B in 𝓝 p.1, Contact B U W := by
  obtain ⟨o⟩ := order_exists h.card
  obtain ⟨c⟩ := o.chart h
  let C := c.curve
  obtain ⟨r,p,g⟩ := C.near (P:=fun _ y => y ∈ W)
    ((continuousAt_snd (p:=(L,x))).eventually (eventually_mem_set.mpr hw))
  have miss : ∃ t ∈ Set.Icc (-r) r, ¬ Weak L U (C.Y L t) := by
    by_contra! e
    exact q (C.cover ((eventually_mem_set.mpr (Icc_mem_nhds (neg_neg_of_pos p) p)).mono e))
  obtain ⟨t,mt,fail⟩ := miss
  have far : ∀ᶠ B in 𝓝 L, ¬ Weak B U (C.Y B t) :=
    (continuousAt_id.prodMk_nhds (g.self_of_nhds t mt).2.2.2).eventually (not_weak_near fail)
  have short : ∀ᶠ y in 𝓝 x, C.z y ∈ Set.Icc (-r) r :=
    C.coords.eventually (eventually_mem_set.mpr (Icc_mem_nhds (neg_neg_of_pos p) p))
  filter_upwards [c.left,(continuousAt_fst (p:=(L,x))).eventually (g.and far).eventually_nhds,
    (continuousAt_snd (p:=(L,x))).eventually short] with a back all small win
  have eq : C.Y a.1 (C.z a.2) = a.2 := by
    rw [o.box_tied win.tied] at back
    exact back
  have hit : Exact a.1 U (C.Y a.1 (C.z a.2)) := by rw [eq]; exact win
  have cont := (all.self_of_nhds.1 _ small).2.2.2
  filter_upwards [all,(continuousAt_id.prodMk_nhds cont).eventually
    (outside_joint hit)] with B data ok
  have ne : U.Nonempty := ⟨o.i,o.left⟩
  have ex := Exact.of_ties ne (data.1 _ small).1 ok
  obtain ⟨b,hb,z⟩ := Levels.contact ne isPreconnected_Icc
    (fun s m => (data.1 s m).2.2.1.continuousWithinAt)
    (fun s m => (data.1 s m).1) small mt ex data.2
  exact ⟨_,(data.1 b hb).2.1,z⟩

end
end Voronoi.Fan
