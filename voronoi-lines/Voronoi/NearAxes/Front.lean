import Voronoi.NearAxes.Direction

/-!
# Producing the angular test from the measured motions
-/

namespace Voronoi.NearAxes

open Finset Exponent Exponent.Count Exponent.Nearest Angular Height ContactOrder ShiftAngles
open scoped Classical
noncomputable section

variable {d n q m b : ℕ} {S : Sample R3 (some d)}
variable {i j k : Finset S.label} {x y u v : S.label}
variable {c t r A C : ℝ} {X V B O : R3} {f : Frame R3} {o : Bool}
variable {p : Polar.Parameters R3 q} {w : S.label → Bool}

variable {F : S.label → S.label → Prop} {U W : Fin b → ℝ}
open Ribbon (Edges Rows)
open AngularScale (live)

open LocalFrames (need)

/-- Conditions at each measured motion relative to a single reference
motion (k,j,u,v) chosen from the path. -/
structure Fits (S : Sample R3 (some d)) (c : ℝ) (k j : Finset S.label) (u v : S.label)
    (i l : Finset S.label) (x y : S.label) (A C : ℝ) : Prop where
  seen : Seen S i l x y c
  adj : dist (point S x i) (point S u k) ≤ 4*c*len S i l x
  own : chord S i x y ≤ c*len S i l x
  ref : chord S k u v ≤ c*len S i l x
  dir : ‖heading S i l x-heading S k j u‖ ≤ c
  lo : A ≤ len S i l x/8
  hi : 8*len S i l x ≤ C

theorem test {U W : Fin (need p d+1) → ℝ} (g : Fine p c) (band : ContactOrder.band S)
    (a : Seen S k j u v c) (d₀ : chord S k u v ≤ S.r k)
    (close : ‖B-(S.L u).u‖ ≤ 1/4) (seq : Polar.Intervals p U W)
    (core : Edges S F → Finset S.label) (row : Rows S F (need p d+1))
    (ok : ∀ t e, Fits S c k j u v (core e) (row t e) e.val.1 e.val.2 (U t) (W t))
    (o : Bool) : ShiftAngles.Test S p core row (face S B o) u v := by
  obtain ⟨f,N,E,T⟩ := choose a band
  let O := origin S k u v
  have pair (t) (e) :
      Sectors.Sight (here S O) p (axes f o) (U t) (W t) (row t e) e.val.1 e.val.2 ∧
      Sectors.Sight (here S (base S core e)) p (axes f o) (U t) (W t) (row t e) e.val.1 e.val.2 := by
    have d := ok t e
    refine two g band d.seen a.core d.adj d.own d.ref ((axes_N f o).trans N) ?_ d.lo d.hi
    rw [axes_T]
    exact (norm_sub_le_norm_sub_add_norm_sub _ (heading S k j u) _).trans
      (by linarith only [d.dir,T])
  refine ⟨k,a.core,d₀,⟨axes f o,U,W,seq,fun t e => (pair t e).1,fun t e => (pair t e).2,?_⟩⟩
  have sz : 1 < need p d+1 := by unfold LocalFrames.need Decomposition.count; omega
  have far : ‖flip B o-(axes f o).e‖ ≤ 1/4 := by rwa [flip_close,E]
  exact fun _ h => front seq (s:=0) (k:=⟨1,sz⟩) (by exact Nat.zero_lt_one)
    row (fun t e => (pair t e).1) far (positive S B o) h

end
end Voronoi.NearAxes
