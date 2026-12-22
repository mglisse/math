import Voronoi.Pin.Limit

/-!
# The order of groups and the count within a group
-/

namespace Voronoi.Pin

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse Bundle
open scoped Classical
noncomputable section

variable {S : Sample R3} {i j k l : Finset S.label} {x y u v : S.label}
variable {N O X Y U V : R3} {a d m r s c θ τ ε δ σ A B C H T K M R ρ κ : ℝ}
variable {n q b D k₀ : ℕ} {P : Angles}
variable {f : ℕ → ℕ} {F : Finset (Finset S.label)}
variable {z : Finset S.label → R3} {g : Finset S.label → Finset S.label}
variable {L : Finset ((R3 × R3) × ℝ)} {𝒢 : Anchors.Grid L} {w : (R3 × R3) × ℝ → ℕ}
variable {E : Finset (S.label × S.label)}

theorem code (u : Joined S N θ ρ z 𝒢 g) (rank : Anchors.Ranks 𝒢 0 w)
    (m : i ∈ S.M) (n : j ∈ S.M)
    (e : w (plot (stretch N θ) S.d z (g i)) = w (plot (stretch N θ) S.d z (g j))) : Guard.band S i = Guard.band S j := by
  have t := rank.inj (u.inside _ (u.mem _ m)) (u.inside _ (u.mem _ n)) e
  rw [u.bands m,u.bands n]
  apply u.band _ (u.mem _ m) _ (u.mem _ n)
  rw [t,dist_self]
  exact mul_nonneg u.low.le ((S.positive_d _ (u.mem _ m)).le.trans (le_max_left _ _))

theorem plan (u : Joined S N θ ρ z 𝒢 g) (rank : Anchors.Ranks 𝒢 0 w) :
    ∃ p : Banded.Plan S, p.group = w ∘ plot (stretch N θ) S.d z ∘ g := by
  let c := w ∘ plot (stretch N θ) S.d z ∘ g
  have make (n : ℕ) : ∃ t : ℝ, 0 < t ∧ ∀ i ∈ S.M, c i = n → S.r i ∈ Set.Icc t (2*t) := by
    by_cases h : ∃ i ∈ S.M, c i = n
    · obtain ⟨i,m,e⟩ := h
      exact ⟨2^Guard.band S i,by positivity,fun _ l a => Dyadic.band (S.positive_r _ l)
        (code u rank l m (a.trans e.symm))⟩
    exact ⟨1,one_pos,fun _ m e => False.elim (h ⟨_,m,e⟩)⟩
  choose t pos a using make
  exact ⟨⟨c,t,pos,fun i m => a _ i m rfl⟩,rfl⟩


def Ready (τ ρ δ : ℝ) (S : Sample R3) := ∃ θ N z, Sites τ θ ρ N S z ∧ 402*θ ≤ δ ∧
  ∃ (L : Finset ((R3 × R3) × ℝ)) (𝒢 : Anchors.Grid L),
    (∀ i ∈ S.M, plot (stretch N θ) S.d z i ∈ L) ∧
      GuardGrid.Padded 𝒢 S.M (plot (stretch N θ) S.d z) S.d

theorem ready (V : Motion) (P : Angles) (p : Settings τ ρ c) :
    Guard.Bound (χ:=none) (Ready τ ρ ((P.atQ 0).δ*c)) := by
  obtain ⟨R,n,f,d,pos,huge,t⟩ := diameter_test V P p
  let b := 2*(V.need+n)+1
  let T := max 800 (100*R/(ρ/100))+1
  have high : 800 < T := lt_add_of_le_of_pos (le_max_left _ _) one_pos
  have gap : 100*R < T*(ρ/100) := (div_lt_iff₀ (div_pos p.pr (by norm_num))).mp
    (lt_add_of_le_of_pos (le_max_right _ _) one_pos)
  obtain ⟨D,a⟩ := Spatial.packing ((R3 × R3) × ℝ) ((2+2/(ρ/100))*512/(ρ/100))
  obtain ⟨k,s⟩ := Spatial.packing ((R3 × R3) × ℝ) (64*T+2)
  obtain ⟨l,h,v⟩ := Banded.compose none (Anchors.amount (D*2+1) k (b+1))
    (Repetition.Small.costs (Guard.slow V b d))
  refine ⟨l,h,?_⟩
  rintro S ⟨θ,N,z,ok,sm,L,F,e,g⟩
  obtain ⟨u,j⟩ := join_sites ok e g
  obtain ⟨r,m⟩ := Anchors.order F
  obtain ⟨o,q⟩ := plan j m
  apply v o
  rw [q]
  exact limit V ok j m sm t pos huge high gap (Nat.lt_succ_self _) a s

theorem grids (V : Motion) (P : Angles) (p : Settings τ ρ c) :
    Guard.Bound (χ:=none) (fun S => ∃ θ N z, Sites τ θ ρ N S z ∧ 402*θ ≤ (P.atQ 0).δ*c) := by
  obtain ⟨D,s⟩ := Spatial.packing ((R3 × R3) × ℝ) 8
  refine (ready V P p).partition (D*2+1) ?_
  rintro S ⟨θ,N,z,a,sm⟩
  letI : DecidableEq ((R3 × R3) × ℝ) := Classical.typeDecidableEq _
  obtain ⟨F,u,l,d⟩ := GuardGrid.pad s S.M (plot (stretch N θ) S.d z) S.d S.positive_d
  refine ⟨ℕ,u,?_,?_⟩
  · have sub : S.M.image u ⊆ range (D*2+1) := by
      intro b hb
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hb
      exact mem_range.mpr (l i hi)
    convert (card_le_card sub).trans_eq (card_range _) using 1
    congr 2
    exact Subsingleton.elim _ _
  intro i _
  have sub : (S.piece u i).M ⊆ S.M := fun _ h => (mem_fiber.mp h).1
  exact ⟨θ,N,z,a.sub sub,sm,_,F (u i),fun _ h => mem_image_of_mem _ (sub h),
    d _ _ sub (fun _ m => (mem_fiber.mp m).2)⟩

end
end Voronoi.Pin
