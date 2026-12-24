import Voronoi.Guard.Limit
import Voronoi.Banded.Compose

/-!
# The group order and the band used inside each group
-/

namespace Voronoi.Guard

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse Nearby
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {N O X Y U V : R3}
variable {K H ξ C c η δ M R τ B : ℝ} {D n m k b q : ℕ} {u v f : ℕ → ℕ}
variable {i j s l : Finset S.label} {x y : S.label}
variable {A J ρ ζ γ θ α : ℝ}
variable {P : Angles χ} {F : Finset (Finset S.label)}
variable {z : Finset S.label → R3} {g : Finset S.label → Finset S.label}
variable {L : Finset (R3 × ℝ)} {𝒢 : Anchors.Grid L} {w : R3 × ℝ → ℕ}
variable {E : Finset (S.label × S.label)} {T : ℝ}

theorem code {G : Finset S.label → R3 × ℝ → Prop}
    (u : GuardGrid.Network 𝒢 S.M (place S z) S.d (band S) G ρ g) (rank : Anchors.Ranks 𝒢 0 w)
    (m : i ∈ S.M) (n : j ∈ S.M)
    (e : w (place S z (g i)) = w (place S z (g j))) : band S i = band S j := by
  have t := rank.inj (u.inside _ (u.mem _ m)) (u.inside _ (u.mem _ n)) e
  rw [u.bands m,u.bands n]
  apply u.band _ (u.mem _ m) _ (u.mem _ n)
  rw [t,dist_self]
  exact mul_nonneg u.low.le ((S.positive_d _ (u.mem _ m)).le.trans (le_max_left _ _))

theorem plan {G : Finset S.label → R3 × ℝ → Prop}
    (u : GuardGrid.Network 𝒢 S.M (place S z) S.d (band S) G ρ g) (rank : Anchors.Ranks 𝒢 0 w) :
    ∃ p : Banded.Plan S, p.group = w ∘ place S z ∘ g := by
  let c := w ∘ place S z ∘ g
  have make (n : ℕ) : ∃ t : ℝ, 0 < t ∧ ∀ i ∈ S.M, c i = n → S.r i ∈ Set.Icc t (2*t) := by
    by_cases h : ∃ i ∈ S.M, c i = n
    · obtain ⟨i,m,e⟩ := h
      exact ⟨2^band S i,by positivity,fun _ l a => Dyadic.band (S.positive_r _ l)
        (code u rank l m (a.trans e.symm))⟩
    exact ⟨1,one_pos,fun _ m e => False.elim (h ⟨_,m,e⟩)⟩
  choose t pos a using make
  exact ⟨⟨c,t,pos,fun i m => a _ i m rfl⟩,rfl⟩

/-- A form of the pair bound closed under partitions even when some
parts use paired orders and some use only common orders. -/
def Bound (Q : Sample R3 χ → Prop) (cost : (ℕ → ℕ) → Prop := Repetition.Small) : Prop :=
  ∃ f : ℕ → ℕ, cost f ∧ ∀ S, Q S →
    S.M.card ≤ (Count.support S.M).card * f (levels S.n)

def Ready (A H K ρ : ℝ) (S : Sample R3 χ) := Patch A H S ∧
  ∃ z, Sites K ρ S z ∧ ∃ (L : Finset (R3 × ℝ)) (𝒢 : Anchors.Grid L),
    (∀ i ∈ S.M, place S z i ∈ L) ∧ GuardGrid.Padded 𝒢 S.M (place S z) S.d

theorem ready {j₀ : ℕ} (p : Tuning P A H B K c M γ ρ) (V : Motion χ)
    (pv : Agreement.Bound j₀ (V.price V.need)) (pz : Agreement.Bound j₀ P.labels) : Bound (χ:=χ) (Ready A H K ρ) (Agreement.Bound j₀) := by
  obtain ⟨R₀,n,f,d,t⟩ := diameter_test p V pv pz
  let R := max 1 R₀
  let b := 2*(V.need+n)+1
  let T := max 400 (100*R/(ρ/100))+1
  have high : 400 < T := lt_add_of_le_of_pos (le_max_left _ _) one_pos
  have gap : 100*R < T*(ρ/100) := (div_lt_iff₀ (div_pos p.pos (by norm_num))).mp
    (lt_add_of_le_of_pos (le_max_right _ _) one_pos)
  obtain ⟨D,a⟩ := Spatial.packing (R3 × ℝ) ((2+2/(ρ/100))*512/(ρ/100))
  obtain ⟨k,s⟩ := Spatial.packing (R3 × ℝ) (64*T+2)
  obtain ⟨l,h,v⟩ := Banded.compose_at j₀ χ (Anchors.amount (D*2+1) k (b+1))
    (f:=cost V b f) (Costs.density ((Agreement.Bound.const (2^b)).mul (pv.add d)))
  refine ⟨l,h,?_⟩
  rintro S ⟨w,z,ok,L,F,e,g⟩
  obtain ⟨u,j⟩ := join_sites ok p.pos p.low e g
  obtain ⟨r,m⟩ := Anchors.order F
  obtain ⟨o,q⟩ := plan j m
  apply v o
  rw [q]
  refine limit p V w ok j m (n:=n) ?_ (le_max_left 1 R₀) high gap (Nat.lt_succ_self _) a s
  intro q Y c D sep
  have l := le_max_right 1 R₀
  exact (t q Y c (D.take le_rfl l) (sep.take _ _)).mono fun _ _ g => g.take le_rfl l

end
end Voronoi.Guard
