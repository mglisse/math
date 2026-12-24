import Voronoi.Chords.Moving

/-!
# A single graph test even if the slopes cover many scales
-/

namespace Voronoi.Chords

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse Bundle Copies
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N T X Y U V W O : R3} {a b d m r s c θ τ ε δ σ h t A B C D E H K M R : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {f g : ℕ → ℕ} {w : Finset S.label → ℝ}
variable {β : Type} [Fintype β] {π₀ : β → S.label} {name : S.label → S.label → β}

variable {W₀ : Table S n}

theorem early_offset (run : Run S F W₀ c δ R) (ne : ∃ x y, F x y) (t : Fin n) :
    ∃ D, 0 < D ∧ (∀ ⦃x y⦄, F x y → ‖(S.L x).p‖ ≤ 201*D ∧ ‖(S.L y).p‖ ≤ 201*D) ∧
      ∀ ⦃x y⦄, F x y → ∀ u, t < u → R*D ≤ S.d (W₀ u x y) := by
  obtain ⟨x,y,h⟩ := ne
  let d := fun e : Edges S F => S.d (W₀ t e.val.1 e.val.2)
  have f : (univ : Finset (Edges S F)).Nonempty := ⟨⟨(x,y),h⟩,mem_univ _⟩
  obtain ⟨e,_,high⟩ := exists_max_image _ d f
  refine ⟨d e,(run.mixed e.property t).pd,?_,fun _ _ g _ l => run.grow e.property g l⟩
  intro u v g
  have b := run.mixed g t
  have r : 201*S.d (W₀ t u v) ≤ 201*d e :=
    mul_le_mul_of_nonneg_left (high ⟨(u,v),g⟩ (mem_univ _)) (by norm_num)
  exact ⟨((S.L u).sizes _).1.trans ((b.size _ b.hit.left).trans r),
    ((S.L v).sizes _).1.trans ((b.size _ b.hit.right).trans r)⟩

def spanRows (V : Motion χ) (P : Angles χ) := V.need + (P.atQ 0).b + 2
def fastRows (V : Motion χ) (P : Angles χ) := 2*spanRows V P+1
def fastFee (V : Motion χ) (P : Angles χ) (h : ℕ) :=
  2^fastRows V P * (V.price V.need h + P.labels h)

theorem fast_slow (V : Motion χ) (P : Angles χ) : Slow (fastFee V P) :=
  (Slow.const _).mul ((V.slow _).add P.slow)

theorem fast (V : Motion χ) (P : Angles χ) (q : ℕ) {W₀ : Table S (fastRows V P)}
    (p : 0 < a) (l : a ≤ c) (sc : c ≤ 1) (k : 0 < (P.atQ 0).K)
    (run : Run S F W₀ c (P.atQ 0).δ (request a (P.atQ 0).K))
    (open₀ : ∀ ⦃x y⦄, F x y → 100*a ≤ c*slope S x y) :
    Sparse univ F q (fastFee V P (levels S.n)) := by
  by_cases ne : ∃ x y, F x y
  case neg => exact Sparse.empty fun x y g => ne ⟨x,y,g⟩
  let L := fun (b : Bool) t x y =>
    decide (‖S.Q (W₀ t x y) x‖ ≤ a/10*S.d (W₀ t x y)) = b
  have size : Fintype.card Bool * spanRows V P < fastRows V P := by simp [fastRows]
  unfold fastFee
  rw [show 2^fastRows V P = Fintype.card Bool ^ fastRows V P by simp]
  refine Sparse.steps L size (fun _ _ _ _ => ⟨_,rfl⟩) ?_
  intro b r
  let G := fun x y => F x y ∧ ∀ t, L b (r t) x y
  have s (n) (e : n ≤ spanRows V P) :
      Run S G (pass W₀ (fun t : Fin n => Count.tail r (Fin.castLE e t)))
        c (P.atQ 0).δ (request a (P.atQ 0).K) :=
    run.take (fun _ _ g => g.1) fun _ _ h => (Count.tail r).strictMono (show
      Fin.castLE e _ < Fin.castLE e _ from h)
  cases b
  · have u : V.need ≤ spanRows V P := by unfold spanRows; omega
    refine ((s V.need u).moving V q le_rfl p l (request_motion p (l.trans sc) k) ?_ sc).grow
      (Nat.le_add_right _ _)
    intro x y g t
    exact le_of_not_ge (of_decide_eq_false (g.2 (Fin.castLE u t).succ))
  have u : (P.atQ 0).b+2 ≤ spanRows V P := by unfold spanRows; omega
  let r₀ := s _ u
  obtain ⟨D,pd,pt,off⟩ := early_offset run ne (r 0)
  have tr : Varying c a 1 (201*D) r₀.steps := by
    refine ⟨?_,fun e => run.narrow e.property.1⟩
    intro t e
    have d := r₀.mixed e.property t
    have w := off e.property.1 _ (first_tail r (Fin.castLE u t))
    refine tall d p l one_pos le_rfl d.turn (by rw [mul_one]; exact open₀ e.property.1)
      (of_decide_eq_true (e.property.2 (Fin.castLE u t).succ)) (pt e.property.1).1
      (pt e.property.1).2 ?_
    have f : 0 ≤ allowance a := by unfold allowance; positivity
    rw [mul_one]
    exact (mul_le_mul_of_nonneg_right (request_offsets p (l.trans sc) k) pd.le).trans
      ((mul_assoc _ _ _).le.trans (mul_le_mul_of_nonneg_left w f))
  exact (Varying.test_graph P q tr (falling p (l.trans sc) (P.atQ 0).pos k)).grow
    (Nat.le_add_left _ _)

end
end Voronoi.Chords
