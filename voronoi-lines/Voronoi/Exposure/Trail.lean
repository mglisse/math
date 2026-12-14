import Voronoi.Exposure.Allowance

/-!
# Annular tests from weak observations in the original coordinates
-/

namespace Voronoi.Exposure

open Finset Exponent Exponent.Nearest Set Filter
open scoped Classical Topology
noncomputable section

variable {α : Type} {L B : α → Site R3} {S T U V : Finset α}
variable {i j k l : α} {x y z p v w e : R3} {t r s : ℝ} {a b d m n G : ℕ}

open Count

variable {S : Sample R3 (some d)} {W T U V : Finset S.label} {i j k l : S.label}
variable {Y : Layout S} {h : S.Hit W i j}
variable {q : ℕ} {safe : Safety S} {G : TestGraph S q} {e : G.edge}

open Local
variable {κ ε δ : ℝ} {O T P U X : R3} {A : Annuli n κ} {s : Scale R3}

/-- For each edge, each successive annulus contains an original
record at the required location. No hypothesis on an inner record. -/
structure Trail (G : TestGraph S q) (s : Scale R3) (O T : R3) (δ : ℝ)
    (A : Annuli n κ) : Prop where
  unit : ‖T‖ = 1
  fine : Fine A δ
  outer : ∀ k, ∀ e, ∃ W, S.Hit W (G.x e) (G.y e) ∧ row A O T (S.Y s W) δ k

theorem shift_row (p : 0 < t) (u : Along O T X t δ) (close : ‖P-X‖ ≤ δ*t)
    (le : 2*δ ≤ ε) : Along O T P t ε := by
  unfold Local.Along at *
  rw [show P-O-t • T = P-X+(X-O-t • T) by abel]
  refine (norm_add_le _ _).trans ?_
  linarith only [close,u,mul_le_mul_of_nonneg_right le p.le]

theorem Trail.usual (w : Trail G s O T δ A) (pos : 0 < δ) (small : δ ≤ 1/2) :
    Reach.Usually (loss d (cap q))
      (fun k => Clear S (labels G) (fun W => row A O T (S.Y s W) δ k)) :=
  clear (fun _ _ _ a b => step_unique w.fine pos small w.unit a b) (labels_size G)

theorem Trail.take (w : Trail G s O T δ A) (pos : 0 < δ) (le : 2*δ ≤ ε) (small : ε ≤ 1)
    (g : Good Y safe) (r : Room Y s O δ A) {V : Finset (Fin n)}
    (enough : (m+1)+loss d (cap q) ≤ V.card) :
    ∃ t : Fin (m+1) ↪o Fin n, ∃ p : 0 < κ, (∀ k, t k ∈ V) ∧
      Fine (suffix A p t) ε ∧ Annular s (g.move G) O T ε (suffix A p t) := by
  have sm : δ ≤ 1/2 := by linarith only [le,small]
  obtain ⟨t,h⟩ := choose_rows (w.usual pos sm) enough
  have p : 0 < κ := pos_of_mul_pos_right
    (lt_of_lt_of_le (by norm_num) w.fine.1) (sq_nonneg _)
  have pick (k : Fin (m+1)) (e : G.edge) : ∃ W,
      row A O T (S.Y s W) δ (t k) ∧ Available S W (G.x e) (G.y e) (labels G) := by
    obtain ⟨W,a,b⟩ := w.outer (t k) e
    exact ⟨W,b,on_edge G e (h k).2 b a⟩
  refine ⟨t,p,fun k => (h k).1,fine_suffix w.fine p t pos le,?_,?_⟩
  · intro e
    obtain ⟨W,⟨a,u,v⟩,b⟩ := pick 0 e
    refine ⟨_,?_,g.both (G:=G) (e:=e) s b⟩
    have d := r.query W (G.x e) (G.y e) (labels G) (t 0)
    have l := row_dist w.unit ((A.lo_pos _).trans_le u.1) sm v
    refine (norm_sub_le_norm_sub_add_norm_sub _ (S.Y s W) _).trans
      ((add_le_add d l.2).trans ?_)
    change _ ≤ 4*A.hi (t 0)
    linarith only [u.1,u.2,A.hi_pos (t 0),mul_le_mul_of_nonneg_right sm (A.lo_pos (t 0)).le]
  · intro k e
    obtain ⟨W,⟨a,u,v⟩,b⟩ := pick k.succ e
    refine ⟨a,u,_,?_,g.both (G:=G) (e:=e) s b⟩
    exact shift_row ((A.lo_pos _).trans_le u.1) v
      ((r.query W (G.x e) (G.y e) (labels G) _).trans
        (mul_le_mul_of_nonneg_left u.1 pos.le)) le

theorem Trail.grow (w : Trail G s O T δ A) (pos : 0 < δ) (le : δ ≤ ε) :
    Trail G s O T ε A := by
  refine ⟨w.unit,w.fine.mono pos le,?_⟩
  intro k e
  obtain ⟨W,a,t,u,v⟩ := w.outer k e
  exact ⟨W,a,t,u,le_trans v (mul_le_mul_of_nonneg_right le
    ((A.lo_pos _).trans_le u.1).le)⟩

end
end Voronoi.Exposure
