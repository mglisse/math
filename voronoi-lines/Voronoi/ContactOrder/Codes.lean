import Voronoi.ContactOrder.Checks

/-!
# Common direction codes and the final reduction
-/

namespace Voronoi.ContactOrder

open Finset Exponent Exponent.Count Nearest Budget
open scoped Classical
noncomputable section

variable {d₀ : ℕ}
variable {S : Sample R3 (some d₀)} {i j l : Finset S.label} {x y : S.label}
variable {b n k q L C h m : ℕ} {R K ε s t d r δ η : ℝ}
open Endpoint Timeline
variable {H F : Finset (Edge S)} {e w z : Edge S} {a : Bool} {P : ListData S b K} {k' : Fin b}

abbrev Alphabet (n : ℕ) := (Bool → Fin n) × (Bool → Fin n)

def letter (P : ListData S b K) (c : R3 → Fin n) (e : Edge S) (k : Fin b) : Alphabet n :=
  (fun a => c (P.chordDir e a),fun a => c (P.ray e k a))

theorem Far.coded (u : Far P H L η) {c : R3 → Fin n}
    (size : ∀ x y, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → c x = c y → ‖x-y‖ < η)
    (many : Fintype.card (Alphabet n)*m < b) (p : 0 < m)
    (pay : ∀ {F} {W : ListData S m K}, F ⊆ H → Coded W F L η → Cheap F C) :
    Cheap H (C*(2*(Fintype.card (Alphabet n))^b)) := by
  refine words (letter P c) many ?_
  intro F s _ g t
  let f : Fin m ↪o Fin b := (Fin.castLEOrderEmb (Nat.le_succ m)).trans g
  let j : Fin (m+1) := 0
  refine pay (W:=P.pick f) s ⟨(u.sub s).pick p f,?_,?_⟩
  · intro a e m w l
    exact (size _ _ (u.unit_chord (s m) a).le (u.unit_chord (s l) a).le
      (congrFun (congrArg Prod.fst (t _ m _ l j j)) a)).le
  intro a e m w l i j
  exact (size _ _ (u.unit_ray (s m) (f i) a).le (u.unit_ray (s l) (f j) a).le
    (congrFun (congrArg Prod.snd (t _ m _ l i.castSucc j.castSucc)) a)).le

theorem CodedTest.long_test (g : CodedTest d₀) : LongTest (some d₀) := by
  intro L
  obtain ⟨m,C,R,η,p,r,d,q,t⟩ := g L
  obtain ⟨n,c,size⟩ := mesh R3 1 d
  let b := Fintype.card (Alphabet n)*m+1
  let A := max R (1/η)
  have f : 1 ≤ A*η := (div_le_iff₀ d).mp (le_max_right _ _)
  refine ⟨b,C*(2*(Fintype.card (Alphabet n))^b)*(2*16),A,Nat.succ_pos _,
    r.trans (le_max_left _ _),?_⟩
  intro S H K P high v z
  have u : Far P H L η := by
    refine ⟨v,Nat.succ_pos _,d,q,?_,?_⟩
    · intro k
      have h := f.trans (mul_le_mul_of_nonneg_right high d.le)
      linarith only [mul_le_mul_of_nonneg_left (P.A.near k) d.le,
        mul_le_mul_of_nonneg_right h P.A.core_pos.le]
    intro e h k
    linarith only [mul_le_mul_of_nonneg_right f (P.A.hi_pos k).le,
      mul_le_mul_of_nonneg_left (z _ h k) d.le]
  refine by_roles H ?_
  intro F s _ r
  exact (u.sub s).coded size (Nat.lt_succ_self _) p
    (fun l w => t ((le_max_left _ _).trans high) w (r.sub l))

end
end Voronoi.ContactOrder
