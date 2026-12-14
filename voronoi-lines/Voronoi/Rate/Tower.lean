import Voronoi.Rate.Intervals

/-!
# Polynomial coordinates with reindexing of the parameters
-/

namespace Voronoi.Rate

open RealAlgebra Polynomial Finset Filter Set
open scoped Classical Topology

variable {I J R S : Type*} [CommRing R] [CommRing S]
variable {A B : Type 1} {W : Type} [TopologicalSpace W]
variable {n m k : ℕ} {a b c d t x y z : ℝ}


/-- The parameter space can change without changing the list of variables.
This lets one use a fixed list of polynomials on triples of parameter values. -/
structure Tower (W : Type) [TopologicalSpace W] where
  R : Type 1 → Type 1
  [comm : ∀ A, CommRing (R A)]
  ctx : ∀ A, Context A W (R A)
  cont : ∀ {A} (p : A) (V : Set W), Varies V ((ctx A).read p)
  sub : ∀ {A B}, (B → A) → R A →+* R B
  spec : ∀ {A B} (f : B → A) (p : B) (w : W),
    ((ctx B).read p w).comp (sub f) = (ctx A).read (f p) w

attribute [instance] Tower.comm

namespace Tower

noncomputable def axis : Tower ℝ where
  R A := (A → ℝ)[X]
  comm := fun _ => inferInstance
  ctx := Context.line
  cont := Context.varies_line
  sub f := Polynomial.mapRingHom (Pi.ringHom fun i => Pi.evalRingHom _ (f i))
  spec f p w := by
    apply DFunLike.ext
    intro a
    change up (Pi.evalRingHom _ p) w (a.map (Pi.ringHom fun i => Pi.evalRingHom _ (f i))) =
      up (Pi.evalRingHom _ (f p)) w a
    rw [at_real,Polynomial.map_map]
    rfl

noncomputable def next (D : Tower W) : Tower (W × ℝ) where
  R A := (D.R A)[X]
  comm := fun _ => inferInstance
  ctx A := (D.ctx A).next
  cont p V q w hw := up_tendsto
    (fun r => ((D.cont p Set.univ r).comp continuous_fst.continuousOn
      (Set.mapsTo_univ _ _) w hw).tendsto)
    (continuous_snd.continuousWithinAt.tendsto) q
  sub f := Polynomial.mapRingHom (D.sub f)
  spec f p w := by
    apply DFunLike.ext
    intro a
    change up ((D.ctx _).read p w.1) w.2 (a.map (D.sub f)) =
      up ((D.ctx _).read (f p) w.1) w.2 a
    rw [at_real,Polynomial.map_map,D.spec]
    rfl

variable (D : Tower W)

noncomputable def pull (f : B → A) (s : Finset (D.R A)) : Finset (D.R B) := s.image (D.sub f)

def same (s : Finset (D.R A)) (p : A) (w v : W) :=
  Agrees s ((D.ctx A).read p w) ((D.ctx A).read p v)

theorem pull_iff {p : B} {w v : W} (f : B → A) (s : Finset (D.R A)) :
    D.same (D.pull f s) p w v ↔ D.same s (f p) w v := by
  have spec (z : W) (u : D.R A) : (D.ctx B).read p z (D.sub f u) = (D.ctx A).read (f p) z u :=
    DFunLike.congr_fun (D.spec f p z) u
  constructor
  · intro h q m
    simpa only [spec] using h (D.sub f q) (Finset.mem_image_of_mem _ m)
  · intro h u m
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp m
    rw [spec,spec]
    exact h q hq

noncomputable def triple (s : Finset (D.R A)) : Finset (D.R (A × A × A)) :=
  D.pull Prod.fst s ∪ (D.pull (fun p => p.2.1) s ∪ D.pull (fun p => p.2.2) s)

theorem triple_iff {a b c : A} {w v : W} (s : Finset (D.R A)) :
    D.same (D.triple s) (a,b,c) w v ↔
      D.same s a w v ∧ D.same s b w v ∧ D.same s c w v := by
  constructor
  · intro g
    exact ⟨(D.pull_iff _ _).mp g.left,(D.pull_iff _ _).mp g.right.left,
      (D.pull_iff _ _).mp g.right.right⟩
  · rintro ⟨x,y,z⟩
    exact Agrees.union ((D.pull_iff (p:=(a,b,c)) Prod.fst s).mpr x)
      (Agrees.union ((D.pull_iff (p:=(a,b,c)) (fun p => p.2.1) s).mpr y)
        ((D.pull_iff (p:=(a,b,c)) (fun p => p.2.2) s).mpr z))

end Tower

end Voronoi.Rate
