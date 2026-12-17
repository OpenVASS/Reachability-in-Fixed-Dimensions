import Proofs.Upper.Aligned.Base
import Proofs.Upper.Line.Track

namespace VASS.Ordinary.Raw.Plane

open Rounding Journey
variable {d p q b t L T B Q : ℕ} {G H W R w u v : List (Arc d)}
    {x y z : Config d} {S : Finset (Fin d)} {i : Fin d}
    {J K : Journey d} {f : Row d} {P : Sheet d}

variable {r m n M k : ℕ} {c : List (Arc d)}
variable {j l : Fin d} {a : Arc d}

open Linear Bounds

def trackSize (L : ℕ) := (L+1)*(L+1) + L

theorem batch_size : ∃ b, ∀ L, trackSize L ≤ elementary b L ∧
    chunkSize L (trackSize L * L + 1) ≤ elementary b L := by
  have h := elementary_start (id : ℕ → ℕ)
  have h₁ : Within (elementaryFamily id) trackSize :=
    ((h.add (.const 1)).mul (h.add (.const 1))).add h
  have hm := (h₁.mul h).add (.const 1)
  have hk := (((Within.const 2).mul hm).add (.const 1)).pow h
  exact h₁.pair (hk.mul (hk.box_bound h hm))

theorem chunk_dim (hd : d ≤ L) (M : ℕ) : chunkSize d M ≤ chunkSize L M := by
  have h := Nat.pow_le_pow_right (show 0 < 2*M+1 from Nat.succ_pos _) hd
  exact Nat.mul_le_mul h (box_mono h hd le_rfl)

theorem batch_split : BatchSplit := by
  obtain ⟨b,hb⟩ := batch_size
  refine ⟨b,?_⟩
  intro d G w p L hd hl hv hw B
  obtain ⟨a,cs,ha,h₁,h₂,h₃,h₄⟩ := Line.track_all hw hl G
  have hs : w ⊆ a := fun e h => h₂ e (hw.subset h) h
  have hm : a.length ≤ trackSize L := (Nat.le_of_succ_le h₁).trans
    ((Nat.mul_le_mul_right _ (Nat.succ_le_succ hl)).trans
      (Nat.le_add_right ..))
  have he : sumRows effect (a :: cs) = effect w := by
    funext i
    rw [effect_sums,List.flatten_cons,effect_append,effect_flatten]
    exact (h₄ i).symm
  have hc : ∀ v ∈ a :: cs, ∀ i, (effect v i).natAbs ≤ trackSize L * L := by
    intro v hv' i
    rcases List.mem_cons.mp hv' with rfl|h
    · exact (effect_bound ha.subset i L (fun _ h => hv _ h _)).trans (Nat.mul_le_mul_right _ hm)
    · exact ((h₃ v h).1.size hl hv _).trans
        (Nat.mul_le_mul_right _ (show L ≤ trackSize L from Nat.le_add_left ..))
  obtain ⟨t,bs,hp,ht,hg⟩ := partition_base hc
  have hn : chunkSize d (trackSize L * L + 1) ≤ B := (chunk_dim hd _).trans (hb L).2
  have ht' (c) (h : c ∈ t ++ bs.flatten) : SimpleCycle G c ∧ c ⊆ a :=
    ⟨(h₃ _ (hp.symm.subset h)).1,(h₃ _ (hp.symm.subset h)).2.trans hs⟩
  refine ⟨a,t,bs,ha,hm.trans (hb L).1,hs,⟨ht.trans hn,fun _ h =>
    ht' _ (List.mem_append_left _ h)⟩,?_,?_⟩
  · intro v h
    obtain ⟨hl,hh⟩ := hg _ h
    rw [he,effect_sums] at hh
    exact ⟨⟨hl.trans hn,fun c hc =>
      ht' c (List.mem_append_right _ (List.mem_flatten.mpr ⟨v,h,hc⟩))⟩,hh⟩
  · intro i
    rw [← he,effect_sums,List.flatten_cons,effect_append,regroup hp,add_assoc]

end VASS.Ordinary.Raw.Plane
