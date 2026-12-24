import Voronoi.Cylinder.Path

/-!
# The three repeated edges exclude the alternating order
-/

namespace Voronoi.Cylinder

open Finset Exponent Departure Reach
open Axial (view)
open scoped Classical
noncomputable section

variable {ι : Type} {a b c d i j k : ι} {V : Finset ι} {E : Finset (ι × ι)}
variable {f g : Frame R3} {L L' : ι → Site R3} {Z : ι → R3} {h : Site R3}
variable {n m q l : ℕ} {l₀ z₀ : Fin n → ℝ} {e : Fin m ↪o Fin n}
variable {s t x y r w A H K B D U R M S ε δ θ η ρ σ α β τ γ : ℝ}
variable {X Y O Q N T W p u v z : R3}
variable {C : Gauge} {G : ι → ι → Prop} {u₀ v₀ : Fin n}

namespace Review
variable (h₀ : Review V L f O S l₀ z₀ a b c d)
include h₀

theorem duel (many : patternFormat.count ≤ n)
    (all : ∀ k, Path f O (L a) (L b) (L c) (L d) (l₀ k) (z₀ k))
    (seen : Contact f O S (L c) (L b) Y s y R) (last : Pair f (L c) (L b) ((L c).foot O) s)
    (later : ∀ k, ∀ t ∈ Set.Icc (l₀ k) (z₀ k), t ≤ s) : False := by
  let Z := (L c).foot O
  let J := 4*S
  let η := spread (L c) (L b) (L a)
  let ζ := spread (L c) (L b) (L d)
  let W := fun i => (L i).inUnits Z 1
  have H := h₀.chart
  have ad := h₀.different many
  have ne := H.dir h₀.mb h₀.mc h₀.cb.symm
  obtain ⟨g,e,tilt⟩ := H.rotate h₀.mc
  obtain ⟨p,q⟩ := spread_bounds ne (H.axis h₀.mc) (H.axis h₀.mb) (H.axis h₀.ma)
  obtain ⟨r',w⟩ := spread_bounds ne (H.axis h₀.mc) (H.axis h₀.mb) (H.axis h₀.md)
  have hc : ‖(L c).u-g.e‖ = 0 := by rw [e,sub_self,norm_zero]
  have bc : ‖(L b).u-g.e‖ ≤ η ∧ ‖(L a).u-g.e‖ ≤ η := at_axis e
  have bd : ‖(L b).u-g.e‖ ≤ ζ ∧ ‖(L d).u-g.e‖ ≤ ζ := at_axis e
  have u : ‖(L c).u-g.e‖ ≤ η := hc.le.trans p.le
  have v : ‖(L c).u-g.e‖ ≤ ζ := hc.le.trans r'.le
  have z : Axial.Duel patternFormat l₀ z₀ g (W a) (W b) (W c) (W d) η ζ (1000*tolerance) J := by
    refine ⟨H.windows,p,q,r',w,fun e => False.elim ((show 0 < J by
      unfold J; linarith only [seen.ps]).ne' e),
      fun k => H.before h₀.ma h₀.mb h₀.ab (tilt k) q bc.2 bc.1
        ((h₀.ord k).1.trans (h₀.ord k).2.1) Z,
      fun k => H.before h₀.ma h₀.mc h₀.ac (tilt k) q bc.2 u (h₀.ord k).1 Z,
      fun k => H.before h₀.mc h₀.mb h₀.cb (tilt k) q u bc.1 (h₀.ord k).2.1 Z,
      fun k => H.before h₀.mc h₀.mb h₀.cb (tilt k) w v bd.1 (h₀.ord k).2.1 Z,
      fun k => H.before h₀.mb h₀.md h₀.bd (tilt k) w bd.1 bd.2 (h₀.ord k).2.2 Z,
      fun k => H.before h₀.mc h₀.md h₀.cd (tilt k) w v bd.2
        ((h₀.ord k).2.1.trans (h₀.ord k).2.2) Z,?_,?_⟩
    · intro k
      obtain ⟨X,t,x,ρ,h,lo,hi,win⟩ := h₀.first k
      have m := member h.pt lo hi
      have ac := ((all k).ac t m).pos
      rw [Axial.view_sub,sub_pos] at ac
      exact h.left lo hi (win _ h₀.mc h₀.ac.symm h₀.cb) (win _ h₀.md ad.symm h₀.bd.symm)
        (tilt k) e ((all k).ab _ m).toSight ((all k).cb _ m).toSight ac.le (later k _ m) seen last
    · intro k
      obtain ⟨X,t,x,ρ,h,lo,hi,win⟩ := h₀.last k
      have m := member h.pt lo hi
      have bd := ((all k).bd t m).pos
      rw [Axial.view_sub,sub_pos] at bd
      exact h.right lo hi (win _ h₀.mb h₀.cb.symm h₀.bd) (win _ h₀.ma h₀.ac ad)
        (tilt k) e ((all k).cd _ m).toSight ((all k).cb _ m).toSight bd.le (later k _ m) seen last
  obtain ⟨_,_,_,_,t⟩ := tuned.scales
  exact z.impossible t many

theorem exclude (many : patternFormat.count + 1 + 10 ≤ n) : False := by
  let m := patternFormat.count
  obtain ⟨e,h⟩ := often h₀.paths many
  let l := e (Fin.last m)
  obtain ⟨Y,s,y,R,seen,lo,hi,_⟩ := h₀.mid l
  have v := member seen.pt lo hi
  let w := (Fin.castLEOrderEmb (Nat.le_succ m)).trans e
  apply (h₀.sub w).duel le_rfl (fun k => h _) seen ((h (Fin.last m)).cb s v)
  intro k t z
  have e₀ : w k < l := e.strictMono (Fin.castSucc_lt_last k)
  have u := h₀.chart.windows.toSpans.separated e₀ z v
  have pos := (h₀.chart.windows.pos (w k)).trans_le z.1
  linarith only [u,pos]

end Review

end
end Voronoi.Cylinder
