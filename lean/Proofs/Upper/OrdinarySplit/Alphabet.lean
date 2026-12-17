import Proofs.Upper.OrdinarySplit.Failure

/-! One bisection per mark. Success pays the entire word.
Failure removes a mark before taking another bisection. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption

open Travel Chain Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain

variable {d P L M U a b n h i j k l N z e c B r : ℕ} {G K : List (Arc d)} {A C : Chunk d}
    {H V : Space d} {D T R S W : Finset (Fin d)} {I : Letter d P} {Z : Reservation d}
    {x y : Stock d} {p q t m u v f g s w p' q' u' v' m' : List (Stock d)}
    {α β δ ε σ : ℝ} {cs ds : List (Visit d P)} {F : Visit d P}

open Outer hiding price
open Outer.RankSelection

variable {X Y M' L' h' j' g₀ f₀ n' e' c' l' k' : ℕ} {μ ν : ℕ → ℕ}
    {Z' Z₁ Z₂ : Reservation d} {K₀ H₀ : Space d} {hZ : ℝ}
variable {f' g' w' t' : List (Stock d)} {ρ η : ℝ}

namespace Plain

open Alphabet

variable {s₀ s₁ t₀ t₁ u₀ v₀ : ℕ} {R₀ : ℕ → ℕ}
variable {E : Visit d P} {es : List (Visit d P)} {x₀ y₀ z₀ : Stock d}
    {i₀ : Fin d}

open Greedy
open Reservation (units units_le units_bound units_nonneg units_add scene_mono)

variable {Ω Ω' : Finset (Mark d P)}
variable {w₀ : ℕ}

theorem split_letters (hr : 3 ≤ r) (ih : Joint e c (r-1)) (sc : Scene G A H L)
    (hV : SmallKernel (silentSpace H A.waiting) L)
    (hd : After r (rankOn H A.waiting) (silentSpace H A.waiting) T)
    (hne : T.Nonempty) (hP : P ≤ L)
    (ht : Rates d L P e (pieces L w₀) μ) (hR : Monotone R₀) :
    AskAfter G A H T y L w₀ c r μ R₀ Ω := by
  induction Ω using Finset.strongInductionOn with
  | _ Ω recu =>
    intro a b x cs α hx hab hv ho hl hp hα hf hm
    by_cases hfull : Greedy.Full (mark (silentSpace H A.waiting) y) Ω cs
    case neg =>
      obtain ⟨Ω',hs,ho'⟩ := ho.smaller hfull
      exact (recu Ω' hs hx hab hv ho' hl hp hα hf hm).relax
        (Finset.card_lt_card hs).le (fun _ => le_rfl) (fun _ => le_rfl)
    have hcs : cs ≠ [] := by
      intro h
      subst cs
      have := end_eq hv (.nil _)
      omega
    obtain ⟨D,hD⟩ := List.exists_mem_of_ne_nil _ hcs
    have hΩ : Ω.Nonempty := ⟨_,ho D hD⟩
    obtain ⟨us,F,ds,rfl,hdon,Ω',hs,hds⟩ := shortest hΩ ho hfull
    obtain ⟨i,hu,hv'⟩ := hv.divide
    obtain ⟨rfl,hF,hrest⟩ := hv'.bounds
    intro s t z hw
    obtain ⟨l,hw₁,hw₂⟩ := Piece.bisect (Finset.card_lt_card hs) hw
    by_cases hit : AllRaised G A (R₀ l) F.last
    · rw [moves_append] at hp hf hm ⊢
      have h₁ : us.length ≤ L+1 := by rw [List.length_append] at hl;omega
      have h₂ : rankOn H A.waiting + rankOn (silentSpace H A.waiting) T ≤ 2*(r-1)+1 := by
        unfold After at hd
        omega
      have hp' := donor_prefix G A H T x y us F ds Ω α ih sc hV h₂ hne hP hx hu hv'
        (ho.subset (List.subset_append_left ..)) hdon hp hα (first_floor hf) (first_travel hm)
        (pieces_bound sc.dim h₁) (ht.positive (R₀ s)) (ht.cap _) (ht.success _) hit
      refine ⟨s,l,hw₁,hp'.relax le_rfl ?_ le_rfl le_rfl⟩
      rw [Nat.add_mul,List.length_append]
      exact Nat.add_le_add_left ((Nat.le_add_left _ _).trans
        (Nat.le_mul_of_pos_right _ (ht.positive _))) _
    have hu' : Visits G A a (F.last+1) (us++[F]) := hu.append (.cons hF (.nil _))
    rw [show us++F::ds = (us++[F])++ds by simp] at hl hp hf hm ⊢
    rw [moves_append] at hp hf hm ⊢
    obtain ⟨i,l',hw',hs'⟩ := after_failure hr ih sc hd ht hR hx hu' (by simp) hF hrest
      (recu Ω' hs) hds hl hp hα hf hm hw₂ hit
    exact ⟨i,l',⟨((Nat.le_add_right ..).trans hw₁.2.2).trans hw'.1,hw'.2⟩,hs'⟩

end Plain

end VASS.Ordinary.Raw.Terminal.Redemption
