import Voronoi.Log.Ribbons

/-!
# A path can change height arbitrarily while staying on one side
-/

namespace Voronoi.Log

open Finset Exponent Exponent.Count
open scoped Classical

variable {α β γ ι κ : Type} {s t r d n m k b h q : ℕ}

namespace Ribbon
open Set
open scoped unitInterval

variable {l r : ℝ} {a b c : Ribbon l r} {p q : ℝ → ℝ}

def times (b : Ribbon l r) (p q : ℝ → ℝ) (rel : ℝ → ℝ → Prop) :=
  {t ∈ I | ∃ z, b.Hits (p t) z ∧ rel (q t) z}

theorem times_closed (b : Ribbon l r) (hp : Continuous p) {rel : ℝ → ℝ → Prop}
    (h : IsClosed {u : ℝ × ℝ | rel (q u.1) (b.angle u.2)}) :
    IsClosed (times b p q rel) := by
  let S := (I ×ˢ I) ∩ {u : ℝ × ℝ | p u.1 = b.level u.2 ∧ rel (q u.1) (b.angle u.2)}
  have compact : IsCompact S := (isCompact_Icc.prod isCompact_Icc).inter_right
    ((isClosed_eq (hp.comp continuous_fst) (b.cont.comp continuous_snd)).inter h)
  have eq : times b p q rel = Prod.fst '' S := by
    ext t
    constructor
    · rintro ⟨mt,_,⟨s,ms,h,rfl⟩,le⟩
      exact ⟨(t,s),⟨⟨mt,ms⟩,h.symm,le⟩,rfl⟩
    · rintro ⟨⟨t,s⟩,⟨⟨mt,ms⟩,h,le⟩,rfl⟩
      exact ⟨mt,_,⟨s,ms,h.symm,rfl⟩,le⟩
  rw [eq]
  exact (compact.image continuous_fst).isClosed

/-- At each height the second path fills an interval. Compactness
makes the two side conditions closed on the parameter of the first
path. Only the second path has to be monotone in height. -/
theorem one_side (b : Ribbon l r) (hp : Continuous p) (hq : Continuous q)
    (ht : ∀ t ∈ I, p t ∈ Icc l r) (miss : ∀ t ∈ I, ¬ b.Hits (p t) (q t)) :
    I ⊆ times b p q (· ≤ ·) ∨ I ⊆ times b p q (· ≥ ·) := by
  have sub : I ⊆ times b p q (· ≤ ·) ∪ times b p q (· ≥ ·) := by
    intro t h
    obtain ⟨z,m⟩ := b.hits (ht t h)
    exact (le_total (q t) z).imp (fun d => ⟨h,z,m,d⟩) (fun d => ⟨h,z,m,d⟩)
  apply (isPreconnected_iff_subset_of_disjoint_closed.mp isPreconnected_Icc) _ _
    (times_closed b hp (isClosed_le (hq.comp continuous_fst) (b.along.comp continuous_snd)))
    (times_closed b (q:=q) (rel:=(· ≥ ·)) hp (isClosed_le (b.along.comp continuous_snd) (hq.comp continuous_fst))) sub
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro t ⟨h,⟨_,_,⟨s,ms,es,rfl⟩,le⟩,_,_,⟨u,mu,eu,rfl⟩,ge⟩
  obtain ⟨v,hv,eq⟩ := (b.connected (p t)).intermediate_value
    (a:=u) (b:=s) ⟨mu,eu⟩ ⟨ms,es⟩ b.along.continuousOn (show q t ∈ Set.Icc _ _ from ⟨ge,le⟩)
  exact miss t h ⟨v,hv.1,hv.2,eq⟩

theorem connect (h : a.Hits (p 0) (q 0)) (k : c.Hits (p 1) (q 1))
    (d : Separate c b) (hp : Continuous p) (hq : Continuous q)
    (ht : ∀ t ∈ I, p t ∈ Icc l r) (miss : ∀ t ∈ I, ¬ b.Hits (p t) (q t)) :
    (Before a b → Before c b) ∧ (Before b a → Before b c) := by
  have zero_mem : (0:ℝ) ∈ I := ⟨le_rfl,zero_le_one⟩
  have one_mem : (1:ℝ) ∈ I := ⟨zero_le_one,le_rfl⟩
  have m := ht 0 zero_mem
  have n := ht 1 one_mem
  rcases b.one_side hp hq ht miss with l|r
  · obtain ⟨_,y,t,le⟩ := l zero_mem
    obtain ⟨_,z,u,le'⟩ := l one_mem
    exact ⟨fun _ => d.orient.resolve_right (fun v => (v n u k).not_ge le'),
      fun v => ((v m t h).not_ge le).elim⟩
  · obtain ⟨_,y,t,ge⟩ := r zero_mem
    obtain ⟨_,z,u,ge'⟩ := r one_mem
    exact ⟨fun v => ((v m h t).not_ge ge).elim,
      fun _ => d.orient.resolve_left (fun v => (v n k u).not_ge ge')⟩

end Ribbon

end Voronoi.Log
