import Voronoi.Departure.Counts

/-!
# Partitioning edges according to the moving endpoint
-/

namespace Voronoi.Departure

open Finset Exponent Axial Reach
open scoped Classical
noncomputable section

variable {ι : Type} {a b c d i j l y z : ι} {V : Finset ι} {E : Finset (ι × ι)}
variable {f : Frame R3} {L : ι → Site R3} {Z : ι → R3} {G F : ι → ι → Prop}
variable {n m q k p D : ℕ} {l₀ z₀ : Fin n → ℝ} {e : Fin m ↪o Fin n}
variable {P Q : Fin n → Prop} {s t x r w A H K ε δ : ℝ} {X Y O : R3}

open Book
variable {B : Book ι n} {u v o : Fin n} {U : ι → ι → ℝ}

def Later (B : Book ι n) (G : ι → ι → Prop) (i j : ι) :=
  ∃ d, G i d ∧ B.len i d < B.len i j

def Side (B : Book ι n) (G : ι → ι → Prop) (q : ℕ) (i j : ι) :=
  G i j ∧ Often (levels q) (fun u => Later B G i j → B.motion i j (B.len i j) u)

def needBoth (q : ℕ) := levels q + (levels q + (loss q + loss q))

theorem Steps.side [LinearOrder ι] (h : Steps B G B.len q) (g : B.Valid)
    (size : B.V.card ≤ m) :
    Counts (Side B G q) (lists n (levels q)*(density m * B.V.card)) := by
  let R (e : Fin (levels q) ↪o Fin n) (i j) :=
    G i j ∧ ∀ u, Later B G i j → B.motion i j (B.len i j) (e u)
  have f (e) : Counts (R e) (density m * B.V.card) := by
    have d : Moving (B.sub e) (R e) B.len q := by
      refine ⟨h.sub e (fun _ _ l => l.1),?_⟩
      intro c b d cb cd l
      refine always fun u t x r p => cb.2 u ⟨d,cd.1,l⟩ t x r ?_
      exact ⟨p.ray,p.narrow,p.lower,p.upper,p.scale,p.travel⟩
    exact fun _ sub => d.count (g.sub e) le_rfl size sub
  refine (Counts.family f).sub ?_
  rintro i j ⟨a,e,z⟩
  exact ⟨e,a,z⟩

theorem sides (g : B.Valid) (h : Steps B G B.len q)
    (r : Steps B.turn (fun i j => G j i) B.turn.len q) (big : needBoth q ≤ n)
    (cb : G c b) : Side B G q c b ∨ Side B.turn (fun i j => G j i) q b c := by
  have enough' : q+q < n := enough (q:=q) (by unfold needBoth at big; omega)
  apply Or.imp (And.intro cb) (And.intro cb)
  apply often_or (k:=loss q+loss q) _ big
  by_cases a : Later B G c b
  case neg => exact always fun _ => .inl fun v => (a v).elim
  by_cases s : Later B.turn (fun i j => G j i) b c
  case neg => exact always fun _ => .inr fun v => (s v).elim
  obtain ⟨i,ci,l⟩ := a
  obtain ⟨j,bj,m⟩ := s
  apply ((h.alternative g enough' cb ci l).and
    (r.alternative g.turn enough' cb bj m)).imp
  exact fun _ v => (Alternative.either g (h.up cb).toEdge v.1 v.2).imp
    (fun t _ => t) (fun t _ => t)

theorem both [LinearOrder ι] (g : B.Valid) (h : Steps B G B.len q)
    (r : Steps B.turn (fun i j => G j i) B.turn.len q) (big : needBoth q ≤ n)
    (size : B.V.card ≤ m) :
    Counts G (lists n (levels q)*(density m * B.V.card) +
      lists n (levels q)*(density m * B.V.card)) :=
  ((h.side g size).add (r.side g.turn size).swap).sub fun _ _ e => sides g h r big e

end
end Voronoi.Departure
