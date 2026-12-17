import Proofs.Upper.Exchange.Common

namespace VASS.Ordinary.Raw.Reward.Layers

open Finset
variable {I : Type} [Fintype I] {x h l g : I → ℤ} {N a b : ℕ}
    {s t u v : Finset I} {f : I → Pick}

open scoped Classical

def total (x h l : I → ℤ) (f : I → Pick) := ∑ i, Pick.read (x i) (h i) (l i) (f i)
def kept (f : I → Pick) := univ.filter fun i => f i = .old
noncomputable def adjust (f : I → Pick) (u v : Finset I) (i : I) :=
  if i ∈ u then Pick.high else if i ∈ v then Pick.low else f i

theorem shrink (hf : u ⊆ kept f) (hu : u.Nonempty) (v : Finset I) :
    (kept (adjust f u v)).card < (kept f).card := by
  apply card_lt_card
  refine ⟨?_,?_⟩
  · intro i hi
    obtain ⟨_,he⟩ := mem_filter.mp hi
    unfold adjust at he
    split at he
    · contradiction
    split at he
    · contradiction
    exact mem_filter.mpr ⟨mem_univ _,he⟩
  · obtain ⟨i,hi⟩ := hu
    intro hc
    have := (mem_filter.mp (hc (hf hi))).2
    simp [adjust,hi] at this

theorem neutral (hf : u ⊆ kept f) (hd : Disjoint u v)
    (hu : ∀ i ∈ u, h i - x i = v.card)
    (hv : ∀ i ∈ v, Pick.read (x i) (h i) (l i) (f i) - l i = u.card) :
    total x h l (adjust f u v) = total x h l f := by
  apply sub_eq_zero.mp
  rw [total,total,← sum_sub_distrib]
  have h₀ : ∀ i, Pick.read (x i) (h i) (l i) (adjust f u v i) -
      Pick.read (x i) (h i) (l i) (f i) =
      (if i ∈ u then (v.card : ℤ) else 0) - (if i ∈ v then (u.card : ℤ) else 0) := by
    intro i
    by_cases h₁ : i ∈ u
    · have h₂ := disjoint_left.mp hd h₁
      simp [adjust,h₁,h₂,(mem_filter.mp (hf h₁)).2,Pick.read,hu i h₁]
    by_cases h₂ : i ∈ v
    · have := hv i h₂
      rw [adjust,if_neg h₁,if_pos h₂,if_neg h₁,if_pos h₂,Pick.read]
      omega
    simp [adjust,h₁,h₂]
  simp_rw [h₀]
  rw [sum_sub_distrib,← sum_filter,← sum_filter]
  simp [mul_comm]

theorem exact_exchange : ExactExchange := by
  intro I _ x h l N hd hs
  let P (n : ℕ) := ∃ f : I → Pick, total x h l f = ∑ i, x i ∧ (kept f).card = n
  have he : ∃ n, P n := ⟨_,fun _ => .old,rfl,rfl⟩
  obtain ⟨f,hf,hk⟩ := Nat.find_spec he
  refine ⟨f,?_,hf⟩
  change (kept f).card ≤ exceptions N
  by_contra! hb
  let r := fun i => Pick.read (x i) (h i) (l i) (f i) - l i
  have h₁ (i) : r i ≤ N := by
    have := hd i
    unfold r
    cases f i <;> simp only [Pick.read] <;> omega
  have h₂ : (surplus N : ℤ) < ∑ i, r i := by
    unfold r
    rw [sum_sub_distrib]
    apply lt_sub_iff_add_lt.mpr
    change _ < total x h l f
    rw [hf]
    exact hs
  obtain ⟨u,v,hu,hd,hp,ha,hb⟩ := boxes (g := fun i => h i-x i)
    (fun i _ => ⟨(hd i).1,(hd i).2.1⟩) hb h₁ h₂
  have h₃ := (shrink hu hp v).trans_eq hk
  exact Nat.find_min he h₃ ⟨_,(neutral hu hd ha hb).trans hf,rfl⟩

end VASS.Ordinary.Raw.Reward.Layers
