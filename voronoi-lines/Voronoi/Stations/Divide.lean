import Voronoi.Stations.Blocks

/-!
# A block of near contacts or a distant contact in every block
-/

namespace Voronoi.Stations

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z z' x' y' : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {a t h w p g : Finset S.label → ℝ}
variable {f : ℕ → ℕ} {root : Finset S.label → Finset S.label}
open Breadth Paths
variable {tag : Keys S n} {axis : Fin n → R3}
variable {b : Frame R3} {B₁ B₂ : Site R3} {D₀ : R3} {α β γ : ℝ}
variable {side : S.label → Prop} {A₀ : Fin n → S.label → S.label → Finset S.label}
variable {G : S.label → S.label → Prop}
variable {u₀ v₀ : Bool} {B : Data S.label}
variable {A₁ : Fin ((n*9+1)*(n+1)+1) → S.label → S.label → Finset S.label}
variable {H₁ : Fin (n*9+1) → ℝ}

abbrev Word (n : ℕ) := Fin (n*9+1) → Fin n × Bool

abbrev Case (n : ℕ) := Fin (n*9+1) ⊕ Word n

def fee (n : ℕ) (f : ℕ → ℕ) := fun j => Fintype.card (Case n)*charge n f j
theorem fee_slow (n : ℕ) (s : Slow f) : Slow (fee n f) :=
  (Slow.const _).mul (charge_slow _ s)

def caseAt (S : Sample R3 χ) (F : S.label → S.label → Prop)
    (A₁ : Fin ((n*9+1)*(n+1)+1) → S.label → S.label → Finset S.label)
    (H₁ : Fin (n*9+1) → ℝ) (k : Case n) (x y : S.label) :=
  F x y ∧ match k with
  | .inl r => ∀ l, ‖S.Q (A₁ (atStep r l) x y) y‖ ≤ H₁ r
  | .inr o => ∀ r, let i := A₁ (atStep r (o r).1) x y
                   H₁ r < ‖S.Q i y‖ ∧ decide (0 ≤ pos S i y) = (o r).2

theorem cases_cover (e : F x y) : ∃ k, caseAt S F A₁ H₁ k x y := by
  by_cases small : ∃ r, ∀ l, ‖S.Q (A₁ (atStep r l) x y) y‖ ≤ H₁ r
  · obtain ⟨r,h⟩ := small
    exact ⟨.inl r,e,h⟩
  push Not at small
  choose l u using small
  exact ⟨.inr (fun r => (l r,decide (0 ≤ pos S (A₁ (atStep r (l r)) x y) y))),e,
    fun r => ⟨u r,rfl⟩⟩

namespace Blocks
variable (d₀ : Blocks (n:=n) S B ε J s F A₁ H₁ u₀ v₀) (p₀ : Board S c ε η J B)
include d₀ p₀

theorem internal (test : AngleTest (χ:=χ) c n f) (q : ℕ) (r : Fin (n*9+1)) (e : F x y) :
    Sparse univ (caseAt S F A₁ H₁ (.inl r)) q (charge n f (levels S.n)) := by
  have inc : StrictMono (@atStep n _ r) := fun _ _ lt =>
    Ribbon.same r (Fin.succ_lt_succ_iff.mpr lt)
  have w := d₀.toRecords.select (G:=caseAt S F A₁ H₁ (.inl r)) (J:=J) d₀.growth
    (fun _ _ h => h.1) _ inc (fun _ _ _ h => d₀.minor _ _ h.1)
  exact (w.both p₀ (d₀.le r e) (fun l _ _ h => h.2 l) (fun l _ _ h => d₀.hi r l h.1)
    test q).grow (Nat.le_add_left _ _)

theorem external (test : AngleTest (χ:=χ) c n f) (q : ℕ) (o : Word n) :
    Sparse univ (caseAt S F A₁ H₁ (.inr o)) q (charge n f (levels S.n)) := by
  let G := caseAt S F A₁ H₁ (.inr o)
  let r := fun j => atStep j (o j).1
  have inc : StrictMono r := fun _ _ lt => Ribbon.later lt _ _
  have w := d₀.toRecords.select (G:=G) (J:=J) d₀.growth
    (fun _ _ h => h.1) _ inc (fun j _ _ h => d₀.minor j _ h.1)
  have long (j) ⦃x y⦄ (e : G x y) :
      Far S s (A₁ (r j) x y) x y ∧ H₁ j < 2*|pos S (A₁ (r j) x y) y| :=
    long_station (w.pin j e) (d₀.lo j) (e.2 j).1
  refine w.remote p₀ test (fun j _ _ e => (long j e).1) ?_
    (fun j => ⟨(o j).2,fun _ _ e => (e.2 j).2⟩) q
  intro i j lt x y z v e h
  have a := (long i e).1
  have b := (long j h).2
  have d : 100*B.diam (A₁ (r i) x y) ≤ H₁ j := d₀.jump lt _ e.1
  change 10*|pos S (A₁ (r i) x y) y| < |pos S (A₁ (r j) z v) v|
  linarith only [a.short,b,d,p₀.base _ a.hit.mem,S.positive_d _ a.hit.mem]

end Blocks

theorem Records.by_steps (d₀ : Records S B ε s F A₁ u₀ v₀) (p₀ : Board S c ε η J B)
    (growth : Strides S J B F A₁) (test : AngleTest (χ:=χ) c n f) (q : ℕ) :
    Sparse univ F q (fee n f (levels S.n)) := by
  by_cases any : ∃ x y, F x y
  · obtain ⟨x,y,h⟩ := any
    obtain ⟨H,d⟩ := d₀.blocks p₀ growth h
    refine Sparse.finite (caseAt S F A₁ H) le_rfl (fun _ _ e => cases_cover e) ?_
    rintro (r|o)
    · exact d.internal p₀ test q r h
    exact d.external p₀ test q o
  exact Sparse.empty fun x y h => any ⟨x,y,h⟩

theorem Records.outer (d₀ : Records S B ε s F A₁ u₀ v₀) (p₀ : Plan S c ε η J B)
    (growth : Gaps (S:=S) B F A₁) (test : AngleTest (χ:=χ) c n f) (q : ℕ) :
    Sparse univ F q (fee n f (levels S.n)) :=
  d₀.by_steps p₀.toBoard (p₀.strides d₀ growth) test q

end
end Voronoi.Stations
