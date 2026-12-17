import Proofs.Upper.Literal.Free
import Proofs.Upper.Planar.Theorem

namespace VASS.Ordinary.Raw.Price

open Journey Chain
variable {d L M B D Q R K N i j m n : ℕ} {G H w u v : List (Arc d)}
    {x y z : Config d} {p : Raw.Price d} {a : Arc d} {f : Row d} {J : Journey d}

theorem Proper.first (h : p.Proper G) (hw : Run G x w y) :
    Run (p.free G) x w y ∨
    ∃ u a v z t, w = u ++ a::v ∧ Run (p.free G) x u z ∧ a ∈ G ∧ a.Fires z t ∧
      Run G t v y ∧ p.total t y < p.total x y := by
  induction hw with
  | nil => exact .inl (.nil _)
  | @cons x z y a w ha hf hw ih =>
    rcases (h.1 a ha).eq_or_lt with he|he
    · have hm := (mem_free (p := p)).mpr ⟨ha,he.symm⟩
      rcases ih with hw'|⟨u,b,v,r,t,rfl,hu,hb,hg,hv,hl⟩
      · exact .inl (.cons hm hf hw')
      refine .inr ⟨a::u,b,v,r,t,rfl,.cons hm hf hu,hb,hg,hv,?_⟩
      have : p.level z = p.level x := by rw [p.step hf,← he,add_zero]
      simpa only [total,this] using hl
    · refine .inr ⟨[],a,w,x,z,rfl,.nil x,ha,hf,hw,?_⟩
      have := p.step hf
      have := h.mono hw
      unfold total
      omega

theorem Proper.split (h : p.Proper G)
    (he : ∀ {x y u}, Run (p.free G) x u y → Flat (p.free G) x y B)
    (hw : Run G x w y) :
    Flat G x y ((p.total x y+1)*(B+2)) := by
  suffices hl : ∀ n, ∀ {x y w}, Run G x w y → p.total x y = n →
      Flat G x y ((n+1)*(B+2)) from hl _ hw rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro x y w hw hn
    rcases h.first hw with hu|⟨u,a,v,z,t,rfl,hu,ha,hf,hv,ht⟩
    · exact ((he hu).mono (p.free_subset G)).weaken (by rw [Nat.succ_mul];omega)
    rw [hn] at ht
    have h₁ := (he hu).mono (p.free_subset G)
    have h₂ := ih _ ht hv rfl
    apply ((h₁.append (Flat.edge ha hf)).append h₂).weaken
    have := Nat.mul_le_mul_right (B+2) (show p.total t y+1 ≤ n from ht)
    rw [Nat.succ_mul n]
    omega

open Bounds

theorem literal : Literal := by
  obtain ⟨a,ha⟩ := scheme_two
  obtain ⟨c,hc⟩ := ((elementary_start (id : ℕ → ℕ)).elementary a).add (.const 2)
  refine ⟨c,?_⟩
  intro d G x y w p L hd hl hv hr h hw
  have hg : cycleRank (p.free G) ≤ 2 := by have := h.rank;omega
  have hf := ha (p.free G) (L := L)
  apply Flat.weaken (h.split (B := elementary a L) ?_ hw)
  · exact Nat.mul_le_mul_left _ (hc L)
  · exact fun hw => hf _ _ _ hd ((p.free_length G).trans hl)
      (fun _ e => hv _ (p.free_subset G e)) hg hw

end VASS.Ordinary.Raw.Price
