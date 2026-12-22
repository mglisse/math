import Voronoi.Paths.Combined

/-!
# Paying a double logarithm for all the gaps
-/

namespace Voronoi.Paths

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v : S.label}
variable {N O Z X Y U V Q W : R3} {b d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {w : Finset S.label → ℝ}
variable {f : ℕ → ℕ}
variable {N₀ : ℕ}
variable {z z' : S.label}
open Breadth
variable {t a : Finset S.label → ℝ}
variable {m l₀' : ℕ}
variable {tag : Keys S n} {axis : Fin n → R3}
variable {C₀ : Finset (Finset S.label × S.label)} {p₀ p₁ p₂ : Finset S.label × S.label}
variable {root : Finset S.label → Finset S.label}
variable {x' y' : S.label}

def shades (k h : ℕ) := Nat.log 2 h + k + 2

theorem shades_small (k : ℕ) : Repetition.Small (shades k) :=
  (Repetition.Small.log.add (Repetition.Small.const k)).add (Repetition.Small.const 2)

theorem plenty (ph : 0 < η) (C : ℝ) :
    ∃ k : ℕ, ∀ n : ℕ, 1 ≤ n →
      C ≤ unitCost η n * 2^(Nat.log 2 n+k+1) := by
  obtain ⟨k,e⟩ := pow_unbounded_of_one_lt (1000000*C/η)
    (by norm_num : (1:ℝ) < 2)
  rw [div_lt_iff₀ ph] at e
  refine ⟨k,?_⟩
  intro n hn
  have pn : (0:ℝ) < n := by exact_mod_cast hn
  have d : (n : ℝ) ≤ 2^(Nat.log 2 n + 1) := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le
  unfold unitCost
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),
    show Nat.log 2 n+k+1 = Nat.log 2 n+1+k by omega,pow_add]
  linarith only [mul_lt_mul_of_pos_right e pn,
    mul_le_mul_of_nonneg_right d (mul_pos ph (by positivity : 0 < (2:ℝ)^k)).le]

theorem budget (ph : 0 < η) (h : 1 ≤ n) :
    0 < unitCost η n ∧ unitCost η n ≤ η := by
  have pn : (1:ℝ) ≤ n := by exact_mod_cast h
  have q : (0:ℝ) < n := by linarith
  unfold unitCost
  exact ⟨by positivity,div_le_self ph.le (by linarith)⟩

theorem scale_up (ph : 0 < η) (pn : 1 ≤ n)
    (big : C ≤ unitCost η n * (2:ℝ)^m) (pb : 0 < b)
    (e : 2^m*b ≤ B) :
    C*b ≤ unitCost η n*B := by
  have q : (0:ℝ) < n := by exact_mod_cast pn
  have pd : 0 < unitCost η n := by unfold unitCost; positivity
  exact (mul_le_mul_of_nonneg_right big pb.le).trans
    ((mul_assoc _ _ _).trans_le (mul_le_mul_of_nonneg_left e pd.le))

def Grows (K c J : ℝ) (S : Sample R3 χ) := ∃ a t, Group S c J a t ∧ Growth S K a t

theorem growing (V : Motion χ) (P : Angles χ) (h : Setup c ε η J) (g : 100*c ≤ (P.atQ 0).δ)
    (pk : 2 ≤ K) (small : K*c ≤ 1) (c₀ : 128000000*c ≤ 1) : Guard.Bound (χ:=χ) (Grows K c J) := by
  obtain ⟨k,l⟩ := plenty h.ph (10000000000000000*J)
  refine (separated V P h g small).layers (shades_small k) ?_
  rintro S ⟨a,t,p,u⟩
  obtain ⟨r,q⟩ := ranks pk S.positive_d
  let m := Nat.log 2 (levels S.n)+k
  let z := fun i => r i % (m+2)
  letI : DecidableEq ℕ := fun _ _ => Classical.propDecidable _
  refine ⟨ℕ,z,(card_le_card ?_).trans (card_range (m+2)).le,?_⟩
  · intro b x
    obtain ⟨i,_,rfl⟩ := mem_image.mp x
    exact mem_range.mpr (Nat.mod_lt _ (by omega))
  intro x mx
  let I := S.piece z x
  have e (i) (v : i ∈ I.M) := mem_fiber.mp (show i ∈ (S.piece z x).M from v)
  have sub : I.M ⊆ S.M := fun _ j => (e _ j).1
  have d := l (levels S.n) (levels_pos _)
  have pn := levels_pos S.n
  have c := budget h.ph pn
  have w : 0 < K := by linarith only [pk]
  have larger (i) (v : i ∈ I.M) (j) (y : j ∈ I.M) (cmp : K*S.d i ≤ S.d j)
      (b : Finset S.label → ℝ) (pos : 0 < b i)
      (grow : ∀ i ∈ S.M, ∀ j ∈ S.M, K*S.d i ≤ S.d j → 2*b i ≤ b j) :
      10000000000000000*J*b i ≤ unitCost η (levels S.n)*b j := by
    have co : r i % (m+2) = r j % (m+2) := (e _ v).2.trans (e _ y).2.symm
    exact scale_up h.ph pn d pos (q.colored (sub v) (sub y) cmp co grow w)
  refine ⟨a,t,p.sub sub,⟨c.1,?_,?_,?_⟩,h,pk,c.2,c₀⟩
  · intro i v j y cmp
    refine larger i v j y cmp S.d (S.positive_d _ (sub v)) ?_
    intro l b u _ g
    exact (mul_le_mul_of_nonneg_right pk (S.positive_d _ b).le).trans g
  · intro i v j y cmp
    exact larger i v j y cmp (fun i => a i*S.d i)
      (mul_pos (p.pa _ (sub v)) (S.positive_d _ (sub v))) u.width
  intro i v j y cmp
  exact larger i v j y cmp t (p.pt _ (sub v)) u.time

end
end Voronoi.Paths
