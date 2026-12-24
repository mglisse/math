import Voronoi.Breadths.Spatial

/-!
# Pinning the near contact at a fixed scale
-/

namespace Voronoi.Breadths

open Finset Exponent Exponent.Count Nearest Budget Orders Short
open scoped Classical
noncomputable section

variable {μ : Tier.Basis}
variable {χ : Option ℕ} {S : Sample R3 χ} {P : Angles χ} {V : ℕ → Motion χ}
variable {q k b m h n : ℕ} {J K γ ρ η δ R H c C A B M : ℝ}
variable {x y f g : ℕ → ℕ} {u v : ℕ → ℕ → ℕ}
variable {T U W : Sample R3 χ → Prop}
open Tier Transverse
attribute [local instance] Exposure.geometry
open Breadth ContactOrder
open Ribbon (Edges Rows)
variable {ε τ : ℝ}

theorem pinned (pz : Rate μ 0 P.labels) (p : Setup c ε η J) (high : 100*c ≤ (P.atQ 0).δ) (n : ℕ) :
    ∃ (m : ℕ) (f : ℕ → ℕ), Rate μ 0 f ∧ Trial (χ:=χ) c ε η J n m f := by
  obtain ⟨K,g⟩ := wide_gap p.pos (P.atQ 0).K
  obtain ⟨D,pack⟩ := Spatial.packing ℝ K
  let m := amount D (P.atQ 0).b
  let b := Fintype.card (Fin n)*(m*2)
  refine ⟨b,_,(Rate.const (Fintype.card (Fin n)^(b+1))).mul pz,?_⟩
  rintro q S w tag val φ s F course ⟨U,sep,ok⟩
  let step := fun (k : Fin n) t x y =>
    ∃ i ∈ U t, ∃ z, Tied S φ ε s (w i) i x y z ∧ tag i z = k
  refine Sparse.steps step (Nat.lt_succ_self (Fintype.card (Fin n)*(m*2))) ?_ ?_
  · intro x y g v
    obtain ⟨i,m,z,e⟩ := ok _ _ g v
    exact ⟨_,i,m,z,e,rfl⟩
  intro k r
  let G := fun x y => F x y ∧ ∀ t, step k (r t) x y
  choose i l z a d using fun t (e : Edges S G) => e.property.2 t
  let t := fun v e => val (i v e) (z v e)
  have turn ⦃v u⦄ (lt : v < u) (e f) :
      Turns c (w (i v e)) (S.r (i v e)) (S.r (i u f))
        (normal S (i v e) (z v e)) (normal S (i u f) (z u f)) (t v e) (t u f) := by
    have b := a v e
    have c := a u f
    refine course.turn _ b.hit.mem _ b.mem _ c.hit.mem _ c.mem ((d v e).trans (d u f).symm)
      ?_ ?_ (sep (r.strictMono lt) _ (l _ _) _ (l _ _))
    · refine (dist_triangle_right _ _ (φ 0)).trans ?_
      linarith only [b.measured,c.measured,b.small]
    refine (dist_triangle_right _ _ (φ 0)).trans ?_
    linarith only [b.measured,c.measured,c.small]
  exact Steps.graph (F:=G) (n:=m) (s:=s) (w:=w) (ε:=ε) (η:=η) (J:=J) P q g high pack
    ⟨p,course.aligned,course.cap,course.lower,i,z,t,fun v e => (a v e).toPin,
      fun _ _ h e f => (turn h e f).swing,fun _ _ h e => .inl (turn h e e).band⟩ le_rfl

end
end Voronoi.Breadths
